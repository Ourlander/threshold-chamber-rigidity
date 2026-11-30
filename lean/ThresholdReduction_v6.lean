import Mathlib

set_option autoImplicit false

namespace ThresholdTarget

open scoped BigOperators

def evalZ {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ) : ℤ :=
  ∑ i, if s i then x i else -x i

def evalR {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℝ) : ℝ :=
  ∑ i, if s i then x i else -x i

-- Nonnegative integer representatives of generic threshold functions.
def Normalized {d : ℕ} (a : Fin d → ℤ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ s : Fin d → Bool, evalZ s a ≠ 0

-- All winning sign rows are imposed; no recursive classification assumed.
def inChamberZ {d : ℕ} (a x : Fin d → ℤ) : Prop :=
  ∀ s : Fin d → Bool, 0 < evalZ s a → 0 ≤ evalZ s x

def inChamberR {d : ℕ} (a : Fin d → ℤ) (x : Fin d → ℝ) : Prop :=
  ∀ s : Fin d → Bool, 0 < evalZ s a → 0 ≤ evalR s x

def strictInteriorZ {d : ℕ} (a x : Fin d → ℤ) : Prop :=
  ∀ s : Fin d → Bool, 0 < evalZ s a → 0 < evalZ s x

def norm1 {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

-- A finite path encoded by a function on natural indices, constrained on 0..N.
def Reachable {d : ℕ} (a : Fin d → ℤ) : Prop :=
  ∃ N : ℕ, ∃ p : ℕ → Fin d → ℤ,
    (∀ i, p 0 i = 0) ∧
    (∀ t, t ≤ N → inChamberZ a (p t)) ∧
    (∀ t, t < N → norm1 (fun i => p (t+1) i - p t i) ≤ 2) ∧
    strictInteriorZ a (p N)

-- Enumerate the entire integer box [-n,n]^d by a finite type.
def decode {d n : ℕ} (x : Fin d → Fin (2*n+1)) : Fin d → ℤ :=
  fun i => ((x i).val : ℤ) - (n : ℤ)

-- Coefficient of q^n, not a truncated comparison between two series.
noncomputable def normCoeff {d : ℕ} (a : Fin d → ℤ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Fin d → Fin (2*n+1) =>
    norm1 (decode (n := n) x) = n ∧ inChamberZ a (decode (n := n) x))).card

-- Equivalence of the actual real cones, not just their chosen weights.
def PermEquivalent {d e : ℕ} (a : Fin d → ℤ) (b : Fin e → ℤ) : Prop :=
  ∃ P : Fin d ≃ Fin e, ∀ x : Fin d → ℝ,
    inChamberR a x ↔ inChamberR b (fun j => x (P.symm j))

-- The statement includes dummy variables, and quantifies over all degrees.
def NaturalRigidityStatement : Prop :=
  ∀ (d e : ℕ) (a : Fin d → ℤ) (b : Fin e → ℤ),
    0 < d → 0 < e → Normalized a → Normalized b →
    Reachable a → Reachable b →
    ((∀ n : ℕ, normCoeff a n = normCoeff b n) ↔ PermEquivalent a b)

end ThresholdTarget

/-! Path bridge for the original ThresholdTarget predicates. Pair coordinates
    are first. No recursively defined notion of accessibility is used. -/
namespace ThresholdAccessibilityV5
open ThresholdTarget
open scoped BigOperators

def tail {n : ℕ} {A : Type} (x : Fin (n+1) → A) : Fin n → A := fun i => x i.succ

theorem cons_tail {n : ℕ} {A : Type} (x : Fin (n+1) → A) :
    Fin.cons (x 0) (tail x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [tail]

theorem eval_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) (v : ℤ) (z : Fin n → ℤ) :
    evalZ (Fin.cons b s) (Fin.cons v z) = (if b then v else -v) + evalZ s z := by
  unfold evalZ
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem eval_head {n : ℕ} (s : Fin (n+1) → Bool) (v : ℤ) (z : Fin n → ℤ) :
    evalZ s (Fin.cons v z) = (if s 0 then v else -v) + evalZ (tail s) z := by
  calc
    evalZ s (Fin.cons v z) = evalZ (Fin.cons (s 0) (tail s)) (Fin.cons v z) := by
      rw [cons_tail]
    _ = _ := eval_cons _ _ _ _

theorem eval_tail_bounds {n : ℕ} (u : Fin n → ℤ) (s : Fin n → Bool)
    (hu : ∀ i, 0 ≤ u i) : -(∑ i, u i) ≤ evalZ s u ∧ evalZ s u ≤ ∑ i, u i := by
  constructor
  · unfold evalZ
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    cases h : s i <;> simp [h] <;> linarith [hu i]
  · unfold evalZ
    apply Finset.sum_le_sum
    intro i hi
    cases h : s i <;> simp [h] <;> linarith [hu i]

theorem norm_cons {n : ℕ} (v : ℤ) (z : Fin n → ℤ) :
    norm1 (Fin.cons v z) = v.natAbs + norm1 z := by
  unfold norm1
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem eval_lower {n : ℕ} (s : Fin n → Bool) (z : Fin n → ℤ) :
    -(norm1 z : ℤ) ≤ evalZ s z := by
  unfold norm1 evalZ
  rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hpos : z i ≤ |z i| := le_abs_self _
  have hneg : -(z i) ≤ |z i| := neg_le_abs _
  cases h : s i <;> simp [h] <;> omega

theorem norm_triangle {n : ℕ} (x y : Fin n → ℤ) :
    norm1 (fun i => x i + y i) ≤ norm1 x + norm1 y := by
  unfold norm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Int.natAbs_add_le (x i) (y i))

theorem path_norm_bound {n : ℕ} (N : ℕ) (y : ℕ → Fin n → ℤ)
    (h0 : ∀ i, y 0 i = 0)
    (hs : ∀ t, t < N → norm1 (fun i => y (t+1) i - y t i) ≤ 2) :
    ∀ t, t ≤ N → norm1 (y t) ≤ 2*t := by
  intro t
  induction t with
  | zero =>
    intro _
    have hz : y 0 = (fun _ => 0) := funext h0
    simp [hz, norm1]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hstep := hs t (by omega)
    have he : y (t+1) = (fun i => y t i + (y (t+1) i - y t i)) := by
      funext i
      ring
    have hh := norm_triangle (y t) (fun i => y (t+1) i - y t i)
    rw [← he] at hh
    omega

def project {n : ℕ} (x : Fin (n+2) → ℤ) : Fin (n+1) → ℤ :=
  Fin.cons (x 0 - tail x 0) (tail (tail x))

def lift {n : ℕ} (B : ℕ) (y : Fin (n+1) → ℤ) : Fin (n+2) → ℤ :=
  Fin.cons ((B : ℤ) + y 0) (Fin.cons (B : ℤ) (tail y))

def pairPoint {n : ℕ} (B : ℕ) : Fin (n+2) → ℤ :=
  Fin.cons (B : ℤ) (Fin.cons (B : ℤ) (fun _ : Fin n => 0))

def diff {n : ℕ} (x y : Fin n → ℤ) : Fin n → ℤ := fun i => x i - y i

theorem diff_cons {n : ℕ} (a b : ℤ) (x y : Fin n → ℤ) :
    diff (Fin.cons a x) (Fin.cons b y) = Fin.cons (a-b) (diff x y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [diff]
  · simp [diff]

theorem project_cons {n : ℕ} (v w : ℤ) (z : Fin n → ℤ) :
    project (Fin.cons v (Fin.cons w z)) = Fin.cons (v-w) z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [project, tail]
  · simp [project, tail]

theorem project_diff {n : ℕ} (x y : Fin (n+2) → ℤ) :
    diff (project x) (project y) = project (diff x y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [project, diff, tail] <;> ring
  · simp [project, diff, tail]

theorem project_contracts {n : ℕ} (x : Fin (n+2) → ℤ) : norm1 (project x) ≤ norm1 x := by
  have hx : x = Fin.cons (x 0) (Fin.cons (tail x 0) (tail (tail x))) := by
    rw [cons_tail (tail x), cons_tail x]
  conv_rhs => rw [hx]
  rw [norm_cons, norm_cons]
  unfold project
  rw [norm_cons]
  have h : (x 0 - tail x 0).natAbs ≤ (x 0).natAbs + (tail x 0).natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le (x 0) (-(tail x 0))
  omega

def mixedRow {n : ℕ} (s : Fin (n+1) → Bool) : Fin (n+2) → Bool :=
  Fin.cons (s 0) (Fin.cons (!s 0) (tail s))

theorem mixed_eval {n : ℕ} (s : Fin (n+1) → Bool) (x : Fin (n+2) → ℤ) :
    evalZ (mixedRow s) x = evalZ s (project x) := by
  have hx : x = Fin.cons (x 0) (Fin.cons (tail x 0) (tail (tail x))) := by
    rw [cons_tail (tail x), cons_tail x]
  conv_lhs => rw [hx]
  unfold mixedRow project
  rw [eval_cons, eval_cons, eval_head]
  cases h : s 0 <;> simp [h] <;> ring

theorem closed_project {n : ℕ} (u : Fin n → ℤ) (p q : ℤ) (x : Fin (n+2) → ℤ)
    (hx : inChamberZ (Fin.cons p (Fin.cons q u)) x) :
    inChamberZ (Fin.cons (p-q) u) (project x) := by
  intro s hs
  have h := mixed_eval s (Fin.cons p (Fin.cons q u))
  rw [project_cons] at h
  have hw : 0 < evalZ (mixedRow s) (Fin.cons p (Fin.cons q u)) := by omega
  have hh := hx _ hw
  rw [mixed_eval] at hh
  exact hh

theorem strict_project {n : ℕ} (u : Fin n → ℤ) (p q : ℤ) (x : Fin (n+2) → ℤ)
    (hx : strictInteriorZ (Fin.cons p (Fin.cons q u)) x) :
    strictInteriorZ (Fin.cons (p-q) u) (project x) := by
  intro s hs
  have h := mixed_eval s (Fin.cons p (Fin.cons q u))
  rw [project_cons] at h
  have hw : 0 < evalZ (mixedRow s) (Fin.cons p (Fin.cons q u)) := by omega
  have hh := hx _ hw
  rw [mixed_eval] at hh
  exact hh

theorem reachable_project {n : ℕ} (u : Fin n → ℤ) (p q : ℤ) :
    Reachable (Fin.cons p (Fin.cons q u)) → Reachable (Fin.cons (p-q) u) := by
  rintro ⟨N, x, h0, hc, hs, ht⟩
  refine ⟨N, (fun t => project (x t)), ?_, ?_, ?_, ?_⟩
  · have hx0 : x 0 = (fun _ => 0) := funext h0
    intro i
    change project (x 0) i = 0
    rw [hx0]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [project, tail]
  · intro t ht'
    exact closed_project u p q _ (hc t ht')
  · intro t ht'
    change norm1 (diff (project (x (t+1))) (project (x t))) ≤ 2
    rw [project_diff]
    exact le_trans (project_contracts _) (hs t ht')
  · exact strict_project u p q _ ht

-- A closed point lifts whenever the positive-positive rows have sufficient
-- slack. The mixed rows are exactly the lower inequalities.
theorem closed_lift {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (B : ℕ) (y : Fin (n+1) → ℤ)
    (hy : inChamberZ (Fin.cons (p-q) u) y) (hb : norm1 y ≤ 2*B) :
    inChamberZ (Fin.cons p (Fin.cons q u)) (lift B y) := by
  intro s hs
  let t : Fin n → Bool := tail (tail s)
  have hbounds := eval_tail_bounds u t hu
  have hlow := eval_lower t (tail y)
  have hn : norm1 y = (y 0).natAbs + norm1 (tail y) := by
    calc
      norm1 y = norm1 (Fin.cons (y 0) (tail y)) := by rw [cons_tail]
      _ = _ := norm_cons _ _
  rw [eval_head, eval_head] at hs
  unfold lift
  rw [eval_head, eval_head]
  change 0 < (if s 0 then p else -p) +
    ((if tail s 0 then q else -q) + evalZ t u) at hs
  change 0 ≤ (if s 0 then (B : ℤ)+y 0 else -((B : ℤ)+y 0)) +
    ((if tail s 0 then (B : ℤ) else -(B : ℤ)) + evalZ t (tail y))
  cases h0 : s 0 <;> cases h1 : tail s 0
  · simp [h0,h1] at hs
    omega
  · simp [h0,h1] at hs ⊢
    have ht : 0 < evalZ (Fin.cons false t) (Fin.cons (p-q) u) := by
      rw [eval_cons]
      simp
      omega
    have hh := hy _ ht
    rw [← cons_tail y, eval_cons] at hh
    simp at hh
    omega
  · simp [h0,h1] at hs ⊢
    have ht : 0 < evalZ (Fin.cons true t) (Fin.cons (p-q) u) := by
      rw [eval_cons]
      simp
      omega
    have hh := hy _ ht
    rw [← cons_tail y, eval_cons] at hh
    simp at hh
    omega
  · simp [h0,h1]
    omega

-- Strict analogue with strictly positive slack, proved directly rather than
-- by identifying topological interior or by an assumed facet theorem.
theorem strict_lift {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (B : ℕ) (y : Fin (n+1) → ℤ)
    (hy : strictInteriorZ (Fin.cons (p-q) u) y) (hb : norm1 y < 2*B) :
    strictInteriorZ (Fin.cons p (Fin.cons q u)) (lift B y) := by
  intro s hs
  let t : Fin n → Bool := tail (tail s)
  have hbounds := eval_tail_bounds u t hu
  have hlow := eval_lower t (tail y)
  have hn : norm1 y = (y 0).natAbs + norm1 (tail y) := by
    calc
      norm1 y = norm1 (Fin.cons (y 0) (tail y)) := by rw [cons_tail]
      _ = _ := norm_cons _ _
  rw [eval_head, eval_head] at hs
  unfold lift
  rw [eval_head, eval_head]
  change 0 < (if s 0 then p else -p) +
    ((if tail s 0 then q else -q) + evalZ t u) at hs
  change 0 < (if s 0 then (B : ℤ)+y 0 else -((B : ℤ)+y 0)) +
    ((if tail s 0 then (B : ℤ) else -(B : ℤ)) + evalZ t (tail y))
  cases h0 : s 0 <;> cases h1 : tail s 0
  · simp [h0,h1] at hs
    omega
  · simp [h0,h1] at hs ⊢
    have ht : 0 < evalZ (Fin.cons false t) (Fin.cons (p-q) u) := by
      rw [eval_cons]
      simp
      omega
    have hh := hy _ ht
    rw [← cons_tail y, eval_cons] at hh
    simp at hh
    omega
  · simp [h0,h1] at hs ⊢
    have ht : 0 < evalZ (Fin.cons true t) (Fin.cons (p-q) u) := by
      rw [eval_cons]
      simp
      omega
    have hh := hy _ ht
    rw [← cons_tail y, eval_cons] at hh
    simp at hh
    omega
  · simp [h0,h1]
    omega

theorem lift_zero {n : ℕ} (B : ℕ) (y : Fin (n+1) → ℤ) (hy : ∀ i, y i = 0) :
    lift B y = pairPoint (n := n) B := by
  have hy' : y = (fun _ => 0) := funext hy
  rw [hy']
  simp [lift, pairPoint] <;> rfl

theorem pair_closed {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q) (B : ℕ) :
    inChamberZ (Fin.cons p (Fin.cons q u)) (pairPoint B) := by
  let y : Fin (n+1) → ℤ := fun _ => 0
  have hy : inChamberZ (Fin.cons (p-q) u) y := by
    intro s hs
    simp [evalZ, y]
  have hn : norm1 y ≤ 2*B := by simp [norm1, y]
  have h := closed_lift u p q hu hw B y hy hn
  rw [lift_zero B y (fun _ => rfl)] at h
  exact h

theorem lift_step {n : ℕ} (B : ℕ) (x y : Fin (n+1) → ℤ) :
    norm1 (diff (lift B x) (lift B y)) = norm1 (diff x y) := by
  unfold lift
  rw [diff_cons, diff_cons, norm_cons, norm_cons]
  have he : norm1 (diff x y) = (x 0-y 0).natAbs + norm1 (diff (tail x) (tail y)) := by
    calc
      norm1 (diff x y) = norm1 (Fin.cons ((diff x y) 0) (tail (diff x y))) := by rw [cons_tail]
      _ = _ := by rw [norm_cons] <;> rfl
  rw [he]
  have h : (B : ℤ) + x 0 - ((B : ℤ) + y 0) = x 0 - y 0 := by ring
  rw [h]
  simp

theorem pair_step {n : ℕ} (t : ℕ) :
    norm1 (diff (pairPoint (n := n) (t+1)) (pairPoint t)) = 2 := by
  unfold pairPoint
  rw [diff_cons, diff_cons, norm_cons, norm_cons]
  have he : ((t+1 : ℕ) : ℤ) - (t : ℤ) = 1 := by omega
  rw [he]
  simp [diff, norm1]

def bufferedPath {n : ℕ} (B : ℕ) (y : ℕ → Fin (n+1) → ℤ) (t : ℕ) : Fin (n+2) → ℤ :=
  lift (min t B) (y (t-B))

theorem buffered_before {n : ℕ} (B : ℕ) (y : ℕ → Fin (n+1) → ℤ)
    (h0 : ∀ i, y 0 i = 0) (t : ℕ) (ht : t ≤ B) :
    bufferedPath B y t = pairPoint t := by
  unfold bufferedPath
  rw [min_eq_left ht, Nat.sub_eq_zero_of_le ht]
  exact lift_zero t (y 0) h0

theorem buffered_after {n : ℕ} (B : ℕ) (y : ℕ → Fin (n+1) → ℤ)
    (t : ℕ) (ht : B ≤ t) : bufferedPath B y t = lift B (y (t-B)) := by
  unfold bufferedPath
  rw [min_eq_right ht]

-- This theorem constructs an actual path of length 2N+1, not just a
-- feasible endpoint. The buffer size N+1 is explicit.
theorem reachable_lift {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q) :
    Reachable (Fin.cons (p-q) u) → Reachable (Fin.cons p (Fin.cons q u)) := by
  rintro ⟨N, y, h0, hc, hs, ht⟩
  let B := N+1
  have hn := path_norm_bound N y h0 hs
  refine ⟨B+N, bufferedPath B y, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [buffered_before B y h0 0 (Nat.zero_le B)]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pairPoint]
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp [pairPoint]
  · intro t htn
    by_cases hb : t ≤ B
    · rw [buffered_before B y h0 t hb]
      exact pair_closed u p q hu hw t
    · have hb' : B ≤ t := by omega
      rw [buffered_after B y t hb']
      have hindex : t-B ≤ N := by omega
      apply closed_lift u p q hu hw B _ (hc _ hindex)
      have h := hn _ hindex
      dsimp [B] at *
      omega
  · intro t htn
    change norm1 (diff (bufferedPath B y (t+1)) (bufferedPath B y t)) ≤ 2
    by_cases hb : t < B
    · rw [buffered_before B y h0 (t+1) (by omega),
          buffered_before B y h0 t (by omega), pair_step]
    · have hb' : B ≤ t := by omega
      rw [buffered_after B y (t+1) (by omega), buffered_after B y t hb', lift_step]
      have he : t+1-B = (t-B)+1 := by omega
      rw [he]
      exact hs (t-B) (by omega)
  · rw [buffered_after B y (B+N) (by omega)]
    have he : B+N-B = N := by omega
    rw [he]
    apply strict_lift u p q hu hw B _ ht
    have h := hn N (Nat.le_refl N)
    dsimp [B]
    omega

theorem winning_pair_reachable_iff {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q) :
    Reachable (Fin.cons p (Fin.cons q u)) ↔ Reachable (Fin.cons (p-q) u) :=
  ⟨reachable_project u p q, reachable_lift u p q hu hw⟩

#print axioms cons_tail
#print axioms eval_cons
#print axioms eval_head
#print axioms eval_tail_bounds
#print axioms norm_cons
#print axioms eval_lower
#print axioms norm_triangle
#print axioms path_norm_bound
#print axioms diff_cons
#print axioms project_cons
#print axioms project_diff
#print axioms project_contracts
#print axioms mixed_eval
#print axioms closed_project
#print axioms strict_project
#print axioms reachable_project
#print axioms closed_lift
#print axioms strict_lift
#print axioms lift_zero
#print axioms pair_closed
#print axioms lift_step
#print axioms pair_step
#print axioms buffered_before
#print axioms buffered_after
#print axioms reachable_lift
#print axioms winning_pair_reachable_iff
end ThresholdAccessibilityV5

/-! Additional bridge: dummy deletion, permutations and a first-step
    winning-set certificate. The path predicates are unchanged. -/
namespace ThresholdAccessibilityV6
open ThresholdTarget ThresholdAccessibilityV5
open scoped BigOperators

def HeadDummy {n : ℕ} (p : ℤ) (u : Fin n → ℤ) : Prop :=
  ∀ s : Fin n → Bool,
    (0 < evalZ (Fin.cons true s) (Fin.cons p u)) ↔
    (0 < evalZ (Fin.cons false s) (Fin.cons p u))

theorem dummy_winning_iff {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) (s : Fin n → Bool) (b : Bool) :
    (0 < evalZ (Fin.cons b s) (Fin.cons p u)) ↔ (0 < evalZ s u) := by
  have h := hd s
  simp only [eval_cons] at h
  change (0 < p + evalZ s u ↔ 0 < -p + evalZ s u) at h
  cases b
  · rw [eval_cons]
    change (0 < -p + evalZ s u) ↔ 0 < evalZ s u
    omega
  · rw [eval_cons]
    change (0 < p + evalZ s u) ↔ 0 < evalZ s u
    omega

theorem dummy_tail_normalized {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (ha : Normalized (Fin.cons p u)) (hd : HeadDummy p u) : Normalized u := by
  refine ⟨?_, ?_⟩
  · intro i
    simpa using ha.1 i.succ
  · intro s hz
    have h := hd s
    have h1 := ha.2 (Fin.cons true s)
    have h2 := ha.2 (Fin.cons false s)
    simp only [eval_cons] at h h1 h2
    change (0 < p + evalZ s u ↔ 0 < -p + evalZ s u) at h
    change p + evalZ s u ≠ 0 at h1
    change -p + evalZ s u ≠ 0 at h2
    omega

theorem tail_norm_le {n : ℕ} (x : Fin (n+1) → ℤ) : norm1 (tail x) ≤ norm1 x := by
  calc
    norm1 (tail x) ≤ (x 0).natAbs + norm1 (tail x) := by omega
    _ = norm1 (Fin.cons (x 0) (tail x)) := (norm_cons _ _).symm
    _ = norm1 x := by rw [cons_tail]

theorem tail_diff {n : ℕ} (x y : Fin (n+1) → ℤ) :
    diff (tail x) (tail y) = tail (diff x y) := rfl

theorem dummy_closed_project {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) (x : Fin (n+1) → ℤ)
    (hx : inChamberZ (Fin.cons p u) x) : inChamberZ u (tail x) := by
  intro s hs
  have hp := hx (Fin.cons true s) ((dummy_winning_iff p u hd s true).2 hs)
  have hm := hx (Fin.cons false s) ((dummy_winning_iff p u hd s false).2 hs)
  rw [← cons_tail x, eval_cons] at hp hm
  simp at hp hm
  omega

theorem dummy_strict_project {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) (x : Fin (n+1) → ℤ)
    (hx : strictInteriorZ (Fin.cons p u) x) : strictInteriorZ u (tail x) := by
  intro s hs
  have hp := hx (Fin.cons true s) ((dummy_winning_iff p u hd s true).2 hs)
  have hm := hx (Fin.cons false s) ((dummy_winning_iff p u hd s false).2 hs)
  rw [← cons_tail x, eval_cons] at hp hm
  simp at hp hm
  omega

theorem dummy_closed_embed {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) (x : Fin n → ℤ) (hx : inChamberZ u x) :
    inChamberZ (Fin.cons p u) (Fin.cons 0 x) := by
  intro s hs
  have hs' : 0 < evalZ (Fin.cons (s 0) (tail s)) (Fin.cons p u) := by
    rw [cons_tail]
    exact hs
  have h := hx (tail s) ((dummy_winning_iff p u hd (tail s) (s 0)).1 hs')
  rw [eval_head]
  simpa using h

theorem dummy_strict_embed {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) (x : Fin n → ℤ) (hx : strictInteriorZ u x) :
    strictInteriorZ (Fin.cons p u) (Fin.cons 0 x) := by
  intro s hs
  have hs' : 0 < evalZ (Fin.cons (s 0) (tail s)) (Fin.cons p u) := by
    rw [cons_tail]
    exact hs
  have h := hx (tail s) ((dummy_winning_iff p u hd (tail s) (s 0)).1 hs')
  rw [eval_head]
  simpa using h

theorem dummy_reachable_iff {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (hd : HeadDummy p u) : Reachable (Fin.cons p u) ↔ Reachable u := by
  constructor
  · rintro ⟨N, x, h0, hc, hs, ht⟩
    refine ⟨N, (fun t => tail (x t)), ?_, ?_, ?_, ?_⟩
    · intro i
      exact h0 i.succ
    · intro t ht'
      exact dummy_closed_project p u hd _ (hc t ht')
    · intro t ht'
      change norm1 (diff (tail (x (t+1))) (tail (x t))) ≤ 2
      rw [tail_diff]
      exact le_trans (tail_norm_le _) (hs t ht')
    · exact dummy_strict_project p u hd _ ht
  · rintro ⟨N, x, h0, hc, hs, ht⟩
    refine ⟨N, (fun t => Fin.cons 0 (x t)), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using h0 j
    · intro t ht'
      exact dummy_closed_embed p u hd _ (hc t ht')
    · intro t ht'
      change norm1 (diff (Fin.cons 0 (x (t+1))) (Fin.cons 0 (x t))) ≤ 2
      rw [diff_cons, norm_cons]
      simpa [diff] using hs t ht'
    · exact dummy_strict_embed p u hd _ ht

-- Coordinate reindexing, with no geometric or recursive assumptions.
def pull {n m : ℕ} {A : Type} (e : Fin n ≃ Fin m) (x : Fin m → A) : Fin n → A :=
  fun i => x (e i)

theorem pull_inverse {n m : ℕ} {A : Type} (e : Fin n ≃ Fin m) (x : Fin m → A) :
    pull e.symm (pull e x) = x := by
  funext i
  simp [pull]

theorem eval_pull {n m : ℕ} (e : Fin n ≃ Fin m) (s : Fin m → Bool) (x : Fin m → ℤ) :
    evalZ (pull e s) (pull e x) = evalZ s x := by
  unfold evalZ pull
  exact e.sum_comp (fun i => if s i then x i else -x i)

theorem norm_pull {n m : ℕ} (e : Fin n ≃ Fin m) (x : Fin m → ℤ) :
    norm1 (pull e x) = norm1 x := by
  unfold norm1 pull
  exact e.sum_comp (fun i => (x i).natAbs)

theorem eval_pull_row {n m : ℕ} (e : Fin n ≃ Fin m) (s : Fin n → Bool) (x : Fin m → ℤ) :
    evalZ s (pull e x) = evalZ (pull e.symm s) x := by
  have h := eval_pull e (pull e.symm s) x
  have he : pull e (pull e.symm s) = s := by
    funext i
    simp [pull]
  rw [he] at h
  exact h

theorem reachable_pull {n m : ℕ} (e : Fin n ≃ Fin m) (a : Fin m → ℤ) :
    Reachable a → Reachable (pull e a) := by
  rintro ⟨N, x, h0, hc, hs, ht⟩
  refine ⟨N, (fun t => pull e (x t)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact h0 (e i)
  · intro t htn s hwin
    rw [eval_pull_row] at hwin ⊢
    exact hc t htn _ hwin
  · intro t htn
    change norm1 (pull e (fun i => x (t+1) i - x t i)) ≤ 2
    rw [norm_pull]
    exact hs t htn
  · intro s hwin
    rw [eval_pull_row] at hwin ⊢
    exact ht _ hwin

theorem reachable_pull_iff {n m : ℕ} (e : Fin n ≃ Fin m) (a : Fin m → ℤ) :
    Reachable (pull e a) ↔ Reachable a := by
  constructor
  · intro h
    have hh := reachable_pull e.symm (pull e a) h
    rw [pull_inverse] at hh
    exact hh
  · exact reachable_pull e a

theorem normalized_pull {n m : ℕ} (e : Fin n ≃ Fin m) (a : Fin m → ℤ)
    (ha : Normalized a) : Normalized (pull e a) := by
  refine ⟨fun i => ha.1 (e i), ?_⟩
  intro s
  rw [eval_pull_row]
  exact ha.2 _

-- Oriented pivotal witness, matching the original geometric definition.
def negRow {d : ℕ} (s : Fin d → Bool) : Fin d → Bool := fun i => !s i

def flipRow {d : ℕ} (s : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  fun i => if i = j then !s i else s i

def Pivotal {d : ℕ} (a : Fin d → ℤ) (j : Fin d) : Prop :=
  ∃ s : Fin d → Bool, s j = true ∧ 0 < evalZ s a ∧ evalZ (flipRow s j) a < 0

theorem eval_negRow {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ) :
    evalZ (negRow s) x = -evalZ s x := by
  unfold evalZ
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : s i <;> simp [negRow, h]

theorem eval_flip_true {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ)
    (j : Fin d) (hj : s j = true) : evalZ s x - evalZ (flipRow s j) x = 2 * x j := by
  unfold evalZ
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [flipRow, hj] <;> ring
  · intro i hi hij
    simp [flipRow, hij]
  · simp

theorem pivotal_nonnegativeZ {d : ℕ} (a x : Fin d → ℤ) (j : Fin d)
    (hp : Pivotal a j) (hx : inChamberZ a x) : 0 ≤ x j := by
  obtain ⟨s, hs, hw, hl⟩ := hp
  have hn : 0 < evalZ (negRow (flipRow s j)) a := by rw [eval_negRow]; omega
  have h1 := hx s hw
  have h2 := hx _ hn
  rw [eval_negRow] at h2
  have h3 := eval_flip_true s x j hs
  omega

-- For nonnegative weights and generic rows, absence of a pivotal witness
-- at the first coordinate means exactly that it is a dummy.
theorem head_dummy_of_not_pivotal {n : ℕ} (p : ℤ) (u : Fin n → ℤ)
    (ha : Normalized (Fin.cons p u)) (hn : ¬ Pivotal (Fin.cons p u) 0) : HeadDummy p u := by
  intro s
  have hp : 0 ≤ p := by simpa using ha.1 0
  have hflip : flipRow (Fin.cons true s) 0 = Fin.cons false s := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [flipRow]
    · simp [flipRow]
  have h1 := ha.2 (Fin.cons true s)
  have h2 := ha.2 (Fin.cons false s)
  constructor
  · intro hw
    by_contra hlose
    apply hn
    refine ⟨Fin.cons true s, by simp, hw, ?_⟩
    rw [hflip]
    omega
  · intro hw
    rw [eval_cons] at hw ⊢
    simp at hw ⊢
    omega

-- First nonzero point: choose the least positive path index with x != 0.
theorem reachable_small_nonzero {d : ℕ} (a : Fin d → ℤ)
    (ha : Normalized a) (hr : Reachable a) :
    ∃ x : Fin d → ℤ, inChamberZ a x ∧ norm1 x ≤ 2 ∧ x ≠ (fun _ => 0) := by
  classical
  obtain ⟨N, x, h0, hc, hs, ht⟩ := hr
  let s : Fin d → Bool := fun _ => true
  have hnonneg : 0 ≤ evalZ s a := by
    unfold evalZ
    apply Finset.sum_nonneg
    intro i hi
    simpa [s] using ha.1 i
  have hwin : 0 < evalZ s a := lt_of_le_of_ne hnonneg (Ne.symm (ha.2 s))
  have hend : x N ≠ (fun _ => 0) := by
    intro he
    have h := ht s hwin
    rw [he] at h
    simp [evalZ] at h
  have hex : ∃ t : ℕ, x t ≠ (fun _ => 0) := ⟨N, hend⟩
  let k := Nat.find hex
  have hk : x k ≠ (fun _ => 0) := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex hend
  have hz : x 0 = (fun _ => 0) := funext h0
  have hk0 : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    apply hk
    simpa [he] using hz
  have hprev : x (k-1) = (fun _ => 0) := by
    by_contra h
    have hh : k ≤ k-1 := Nat.find_min' hex h
    omega
  have hstep := hs (k-1) (by omega)
  have he : k-1+1 = k := by omega
  rw [he, hprev] at hstep
  refine ⟨x k, hc k hkN, ?_, hk⟩
  simpa using hstep

-- A winning set is specified by the losing row with minus signs exactly
-- on the set; for nonnegative weights this is the maximal such row.
def outsideRow {d : ℕ} (S : Finset (Fin d)) : Fin d → Bool := fun i => decide (i ∉ S)

def WinningSet {d : ℕ} (a : Fin d → ℤ) (S : Finset (Fin d)) : Prop :=
  evalZ (outsideRow S) a < 0

theorem support_card_bound {d : ℕ} (x : Fin d → ℤ) :
    (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ norm1 x := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun i => x i ≠ 0)
  change S.card ≤ norm1 x
  calc
    S.card = ∑ _i ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ S, (x i).natAbs := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      omega
    _ ≤ norm1 x := by
      unfold norm1
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)

theorem small_point_winning_support {d : ℕ} (a x : Fin d → ℤ)
    (ha : Normalized a) (hx : inChamberZ a x) (hpos : ∀ i, 0 ≤ x i)
    (hn : norm1 x ≤ 2) (hne : x ≠ (fun _ => 0)) :
    ∃ S : Finset (Fin d), S.Nonempty ∧ S.card ≤ 2 ∧ WinningSet a S := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun i => x i ≠ 0)
  have hsome : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hsome
  have hjS : j ∈ S := by simp [S, hj]
  have hsum : 0 < ∑ i, x i := by
    have hh : x j ≤ ∑ i, x i := Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)
    have hjp : 0 < x j := lt_of_le_of_ne (hpos j) (Ne.symm hj)
    omega
  have he : evalZ (outsideRow S) x = -(∑ i, x i) := by
    unfold evalZ
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x i = 0 <;> simp [outsideRow, S, h]
  refine ⟨S, ⟨j, hjS⟩, le_trans (support_card_bound x) hn, ?_⟩
  unfold WinningSet
  by_contra h
  have hw : 0 < evalZ (outsideRow S) a := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (ha.2 _))
  have hc := hx _ hw
  omega

theorem reachable_winning_support {d : ℕ} (a : Fin d → ℤ)
    (ha : Normalized a) (he : ∀ j, Pivotal a j) (hr : Reachable a) :
    ∃ S : Finset (Fin d), S.Nonempty ∧ S.card ≤ 2 ∧ WinningSet a S := by
  obtain ⟨x, hx, hn, hne⟩ := reachable_small_nonzero a ha hr
  exact small_point_winning_support a x ha hx (fun j => pivotal_nonnegativeZ a x j (he j) hx) hn hne

-- Supersets of a winning set are winning by coordinatewise monotonicity.
theorem winning_superset {d : ℕ} (a : Fin d → ℤ) (ha : ∀ i, 0 ≤ a i)
    (S T : Finset (Fin d)) (hst : S ⊆ T) (hw : WinningSet a S) : WinningSet a T := by
  classical
  have hle : evalZ (outsideRow T) a ≤ evalZ (outsideRow S) a := by
    unfold evalZ
    apply Finset.sum_le_sum
    intro i hi
    by_cases hS : i ∈ S
    · have hT := hst hS
      simp [outsideRow, hS, hT]
    · by_cases hT : i ∈ T
      · simp [outsideRow, hS, hT]
        have hn := ha i
        omega
      · simp [outsideRow, hS, hT]
  exact lt_of_le_of_lt hle hw

theorem reachable_winning_pair {d : ℕ} (a : Fin d → ℤ)
    (hd : 2 ≤ d) (ha : Normalized a) (he : ∀ j, Pivotal a j) (hr : Reachable a) :
    ∃ i j : Fin d, i ≠ j ∧ WinningSet a {i,j} := by
  classical
  obtain ⟨S, hS, hc, hw⟩ := reachable_winning_support a ha he hr
  have hp : 0 < S.card := Finset.card_pos.mpr hS
  by_cases h1 : S.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hex : ∃ j : Fin d, j ≠ i := by
      by_cases hz : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h
        have hh := congrArg Fin.val h
        simp at hh
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro h
        have hh := congrArg Fin.val h
        simp at hh
        omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨i, j, Ne.symm hj, winning_superset a ha.1 S {i,j} ?_ hw⟩
    rw [hi]
    simp
  · have h2 : S.card = 2 := by omega
    obtain ⟨i,j,hij,hs⟩ := Finset.card_eq_two.mp h2
    exact ⟨i,j,hij,hs ▸ hw⟩

-- Reduced mixed weights are generic, directly from the mixed-row formula.
theorem pair_tail_normalized {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (ha : Normalized (Fin.cons p (Fin.cons q u))) (hpq : q ≤ p) :
    Normalized (Fin.cons (p-q) u) := by
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp; omega
    · simpa using ha.1 j.succ.succ
  · intro s
    have h := ha.2 (mixedRow s)
    rw [mixed_eval, project_cons] at h
    exact h

-- A one-coordinate normalized chamber is accessible (unit path).
theorem one_reachable (a : Fin 1 → ℤ) (ha : Normalized a) : Reachable a := by
  have ha0 : 0 < a 0 := by
    have h := ha.2 (fun _ => true)
    simp [evalZ, Fin.sum_univ_one] at h
    have hh := ha.1 0
    omega
  refine ⟨1, (fun t _ => (t : ℤ)), ?_, ?_, ?_, ?_⟩
  · simp
  · intro t ht s hw
    have h : s 0 = true := by
      cases h0 : s 0 <;> simp [evalZ, Fin.sum_univ_one, h0] at hw ⊢ <;> omega
    simp [evalZ, Fin.sum_univ_one, h]
  · intro t ht
    have he : t = 0 := by omega
    subst t
    simp [norm1, Fin.sum_univ_one]
  · intro s hw
    have h : s 0 = true := by
      cases h0 : s 0 <;> simp [evalZ, Fin.sum_univ_one, h0] at hw ⊢ <;> omega
    simp [evalZ, Fin.sum_univ_one, h]

-- The winning-set predicate is exactly the usual weight inequality.
theorem winning_set_weight_iff {d : ℕ} (a : Fin d → ℤ) (S : Finset (Fin d)) :
    WinningSet a S ↔ (∑ i, a i) < 2 * (∑ i ∈ S, a i) := by
  classical
  have he : evalZ (outsideRow S) a =
      (∑ i, a i) - 2 * (∑ i ∈ S, a i) := by
    calc
      evalZ (outsideRow S) a = ∑ i, (a i - (if i ∈ S then 2 * a i else 0)) := by
        unfold evalZ
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [outsideRow, h] <;> ring
      _ = (∑ i, a i) - 2 * (∑ i ∈ S, a i) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.mul_sum]
        have hS : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
        rw [hS]
  unfold WinningSet
  rw [he]
  omega

theorem normalized_zero_impossible (a : Fin 0 → ℤ) : ¬ Normalized a := by
  intro ha
  have h := ha.2 (fun _ => true)
  simp [evalZ] at h

#print axioms dummy_winning_iff
#print axioms dummy_tail_normalized
#print axioms tail_norm_le
#print axioms tail_diff
#print axioms dummy_closed_project
#print axioms dummy_strict_project
#print axioms dummy_closed_embed
#print axioms dummy_strict_embed
#print axioms dummy_reachable_iff
#print axioms pull_inverse
#print axioms eval_pull
#print axioms norm_pull
#print axioms eval_pull_row
#print axioms reachable_pull
#print axioms reachable_pull_iff
#print axioms normalized_pull
#print axioms eval_negRow
#print axioms eval_flip_true
#print axioms pivotal_nonnegativeZ
#print axioms head_dummy_of_not_pivotal
#print axioms reachable_small_nonzero
#print axioms support_card_bound
#print axioms small_point_winning_support
#print axioms reachable_winning_support
#print axioms winning_superset
#print axioms reachable_winning_pair
#print axioms pair_tail_normalized
#print axioms one_reachable
#print axioms winning_set_weight_iff
#print axioms normalized_zero_impossible
end ThresholdAccessibilityV6
