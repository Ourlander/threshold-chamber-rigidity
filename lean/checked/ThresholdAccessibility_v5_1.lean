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
