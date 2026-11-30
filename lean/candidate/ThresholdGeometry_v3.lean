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

/-! Geometry bridge, candidate extension to ThresholdTarget.
    All chamber predicates below are the original predicates, not recursive
    definitions. No theorem about accessibility or rigidity is assumed. -/
namespace ThresholdGeometry
open scoped BigOperators
open ThresholdTarget

set_option autoImplicit false

-- Sign reversal and the oriented pivotal-coordinate condition.
def negRow {d : ℕ} (s : Fin d → Bool) : Fin d → Bool := fun i => !s i

def flipRow {d : ℕ} (s : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  fun i => if i = j then !s i else s i

theorem evalZ_negRow {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ) :
    evalZ (negRow s) x = -evalZ s x := by
  unfold evalZ
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : s i <;> simp [negRow, h]

theorem evalR_negRow {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℝ) :
    evalR (negRow s) x = -evalR s x := by
  unfold evalR
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : s i <;> simp [negRow, h]

theorem evalR_flip_true {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℝ)
    (j : Fin d) (hj : s j = true) :
    evalR s x - evalR (flipRow s j) x = 2 * x j := by
  unfold evalR
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp [flipRow, hj] <;> ring
  · intro i hi hij
    simp [flipRow, hij]
  · simp

def Pivotal {d : ℕ} (a : Fin d → ℤ) (j : Fin d) : Prop :=
  ∃ s : Fin d → Bool, s j = true ∧ 0 < evalZ s a ∧ evalZ (flipRow s j) a < 0

theorem pivotal_nonnegative {d : ℕ} (a : Fin d → ℤ) (x : Fin d → ℝ)
    (j : Fin d) (hp : Pivotal a j) (hx : inChamberR a x) : 0 ≤ x j := by
  obtain ⟨s, hs, hw, hl⟩ := hp
  have hn : 0 < evalZ (negRow (flipRow s j)) a := by
    rw [evalZ_negRow]
    omega
  have h1 := hx s hw
  have h2 := hx (negRow (flipRow s j)) hn
  rw [evalR_negRow] at h2
  have h3 := evalR_flip_true s x j hs
  linarith

-- Parity: a winning row at an odd lattice point in the closed cone is strict.
theorem evalZ_sum_parity {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ) :
    evalZ s x = (∑ i, x i) - 2 * (∑ i, if s i then 0 else x i) := by
  unfold evalZ
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : s i <;> simp [h] <;> ring

theorem odd_chamber_strict {d : ℕ} (a x : Fin d → ℤ)
    (hx : inChamberZ a x) (ho : (∑ i, x i) % 2 = 1) : strictInteriorZ a x := by
  intro s hs
  have h := hx s hs
  have hp := evalZ_sum_parity s x
  omega

-- Evaluation of a row after prepending one coordinate.
theorem evalZ_cons {n : ℕ} (b : Bool) (s : Fin n → Bool)
    (v : ℤ) (z : Fin n → ℤ) :
    evalZ (Fin.cons b s) (Fin.cons v z) = (if b then v else -v) + evalZ s z := by
  unfold evalZ
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem evalR_cons {n : ℕ} (b : Bool) (s : Fin n → Bool)
    (v : ℝ) (z : Fin n → ℝ) :
    evalR (Fin.cons b s) (Fin.cons v z) = (if b then v else -v) + evalR s z := by
  unfold evalR
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

def tailRow {n : ℕ} (s : Fin (n+1) → Bool) : Fin n → Bool := fun i => s i.succ

theorem row_cons_tail {n : ℕ} (s : Fin (n+1) → Bool) :
    Fin.cons (s 0) (tailRow s) = s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [tailRow]

theorem evalZ_head_tail {n : ℕ} (s : Fin (n+1) → Bool) (v : ℤ) (z : Fin n → ℤ) :
    evalZ s (Fin.cons v z) = (if s 0 then v else -v) + evalZ (tailRow s) z := by
  calc
    evalZ s (Fin.cons v z) = evalZ (Fin.cons (s 0) (tailRow s)) (Fin.cons v z) := by
      rw [row_cons_tail]
    _ = _ := evalZ_cons (s 0) (tailRow s) v z

theorem evalR_head_tail {n : ℕ} (s : Fin (n+1) → Bool) (v : ℝ) (z : Fin n → ℝ) :
    evalR s (Fin.cons v z) = (if s 0 then v else -v) + evalR (tailRow s) z := by
  calc
    evalR s (Fin.cons v z) = evalR (Fin.cons (s 0) (tailRow s)) (Fin.cons v z) := by
      rw [row_cons_tail]
    _ = _ := evalR_cons (s 0) (tailRow s) v z

-- Bound for agreeing signs, derived from nonnegative tail weights.
theorem evalZ_tail_bounds {n : ℕ} (u : Fin n → ℤ) (s : Fin n → Bool)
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

theorem evalR_abs_lower {n : ℕ} (z : Fin n → ℝ) (s : Fin n → Bool) :
    -(∑ i, |z i|) ≤ evalR s z := by
  unfold evalR
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  cases h : s i <;> simp [h] <;> linarith [le_abs_self (z i), neg_abs_le (z i)]

noncomputable def minRow {n : ℕ} (z : Fin n → ℝ) : Fin n → Bool := fun i => decide (z i ≤ 0)

theorem evalR_minRow {n : ℕ} (z : Fin n → ℝ) : evalR (minRow z) z = -(∑ i, |z i|) := by
  unfold evalR
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : z i ≤ 0
  · simp [minRow, h, abs_of_nonpos h]
  · have hp : 0 ≤ z i := le_of_lt (lt_of_not_ge h)
    simp [minRow, h, abs_of_nonneg hp]

-- Genericity of the reduced weight vector follows from genericity upstairs.
theorem reduced_generic {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (ha : Normalized (Fin.cons p (Fin.cons q u))) (hpq : q ≤ p)
    (hu : ∀ i, 0 ≤ u i) : Normalized (Fin.cons (p-q) u) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using sub_nonneg.mpr hpq
    · simpa using hu j
  · intro s
    have h := ha.2 (Fin.cons (s 0) (Fin.cons (!s 0) (tailRow s)))
    rw [evalZ_head_tail]
    simp only [evalZ_cons] at h
    cases hb : s 0 <;> simp [hb] at h ⊢ <;> omega

-- Exact product inequality, even without essentiality of the tail.
-- Pair coordinates are first, in the order p,q. The rest are u.
theorem winning_pair_geometry {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (z : Fin n → ℝ) (v w : ℝ) :
    inChamberR (Fin.cons p (Fin.cons q u)) (Fin.cons v (Fin.cons w z)) ↔
      inChamberR (Fin.cons (p-q) u) (Fin.cons (v-w) z) ∧ (∑ i, |z i|) ≤ v+w := by
  constructor
  · intro hx
    constructor
    · intro s hs
      rw [evalR_head_tail]
      rw [evalZ_head_tail] at hs
      have h := hx (Fin.cons (s 0) (Fin.cons (!s 0) (tailRow s)))
      simp only [evalZ_cons, evalR_cons] at h
      cases hb : s 0 <;> simp [hb] at h hs ⊢ <;> (have hh := h (by omega); linarith)
    · have hb := (evalZ_tail_bounds u (minRow z) hu).1
      have ht : 0 < evalZ (Fin.cons true (Fin.cons true (minRow z))) (Fin.cons p (Fin.cons q u)) := by
        simp [evalZ_cons]
        omega
      have h := hx _ ht
      simp [evalR_cons, evalR_minRow] at h
      linarith
  · rintro ⟨hred, habs⟩ s hs
    let t : Fin n → Bool := tailRow (tailRow s)
    have hb := evalZ_tail_bounds u t hu
    have hz := evalR_abs_lower z t
    rw [evalZ_head_tail, evalZ_head_tail] at hs
    rw [evalR_head_tail, evalR_head_tail]
    change 0 < (if s 0 then p else -p) +
      ((if tailRow s 0 then q else -q) + evalZ t u) at hs
    change 0 ≤ (if s 0 then v else -v) +
      ((if tailRow s 0 then w else -w) + evalR t z)
    cases h0 : s 0 <;> cases h1 : tailRow s 0
    · simp [h0, h1] at hs
      omega
    · simp [h0, h1] at hs ⊢
      have ht : 0 < evalZ (Fin.cons false t) (Fin.cons (p-q) u) := by
        simp [evalZ_cons]
        omega
      have hh := hred _ ht
      simp [evalR_cons] at hh
      linarith
    · simp [h0, h1] at hs ⊢
      have ht : 0 < evalZ (Fin.cons true t) (Fin.cons (p-q) u) := by
        simp [evalZ_cons]
        omega
      have hh := hred _ ht
      simp [evalR_cons] at hh
      linarith
    · simp [h0, h1]
      linarith

-- The half-line product follows for reduced chambers whose unmerged
-- coordinates are all pivotal. This hypothesis is NOT yet inferred from
-- essentiality of the original chamber in this module.
theorem winning_pair_halfline {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (he : ∀ i : Fin n, Pivotal (Fin.cons (p-q) u) i.succ)
    (z : Fin n → ℝ) (v w : ℝ) :
    inChamberR (Fin.cons p (Fin.cons q u)) (Fin.cons v (Fin.cons w z)) ↔
      inChamberR (Fin.cons (p-q) u) (Fin.cons (v-w) z) ∧ 0 ≤ v+w-(∑ i, z i) := by
  rw [winning_pair_geometry u p q hu hw z v w]
  have habs (hx : inChamberR (Fin.cons (p-q) u) (Fin.cons (v-w) z)) :
      (∑ i, |z i|) = ∑ i, z i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := pivotal_nonnegative _ _ i.succ (he i) hx
    have hn : 0 ≤ z i := by simpa using h
    exact abs_of_nonneg hn
  constructor
  · rintro ⟨hx, hh⟩
    rw [habs hx] at hh
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hh⟩
    rw [habs hx]
    exact ⟨hx, by linarith⟩

-- The pivotal status of an unmerged coordinate is preserved by reduction.
theorem flipRow_cons_succ {n : ℕ} (b : Bool) (s : Fin n → Bool) (j : Fin n) :
    flipRow (Fin.cons b s) j.succ = Fin.cons b (flipRow s j) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · have h : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simp [flipRow, h]
  · simp [flipRow]

theorem pivotal_tail_reduced {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q) (j : Fin n)
    (he : Pivotal (Fin.cons p (Fin.cons q u)) j.succ.succ) :
    Pivotal (Fin.cons (p-q) u) j.succ := by
  obtain ⟨s, hs, hwin, hlose⟩ := he
  let t : Fin n → Bool := tailRow (tailRow s)
  have hrow : s = Fin.cons (s 0) (Fin.cons (tailRow s 0) t) := by
    calc
      s = Fin.cons (s 0) (tailRow s) := (row_cons_tail s).symm
      _ = _ := by
        exact congrArg (fun r : Fin (n+1) → Bool => Fin.cons (s 0) r)
          (row_cons_tail (tailRow s)).symm
  have htail : t j = true := hs
  have hwin' : 0 < evalZ (Fin.cons (s 0) (Fin.cons (tailRow s 0) t))
      (Fin.cons p (Fin.cons q u)) := by
    rw [← hrow]
    exact hwin
  have hlose' : evalZ (flipRow (Fin.cons (s 0) (Fin.cons (tailRow s 0) t)) j.succ.succ)
      (Fin.cons p (Fin.cons q u)) < 0 := by
    rw [← hrow]
    exact hlose
  rw [flipRow_cons_succ, flipRow_cons_succ] at hlose'
  simp only [evalZ_cons] at hwin' hlose'
  have hb := (evalZ_tail_bounds u t hu).2
  have hc := (evalZ_tail_bounds u (flipRow t j) hu).1
  cases h0 : s 0 <;> cases h1 : tailRow s 0
  · simp [h0, h1] at hwin'
    omega
  · simp [h0, h1] at hwin' hlose'
    refine ⟨Fin.cons false t, ?_, ?_, ?_⟩
    · simpa using htail
    · simp [evalZ_cons] <;> omega
    · simp [flipRow_cons_succ, evalZ_cons] <;> omega
  · simp [h0, h1] at hwin' hlose'
    refine ⟨Fin.cons true t, ?_, ?_, ?_⟩
    · simpa using htail
    · simp [evalZ_cons] <;> omega
    · simp [flipRow_cons_succ, evalZ_cons] <;> omega
  · simp [h0, h1] at hlose'
    omega

theorem winning_pair_halfline_of_pivotal {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (he : ∀ i : Fin n, Pivotal (Fin.cons p (Fin.cons q u)) i.succ.succ)
    (z : Fin n → ℝ) (v w : ℝ) :
    inChamberR (Fin.cons p (Fin.cons q u)) (Fin.cons v (Fin.cons w z)) ↔
      inChamberR (Fin.cons (p-q) u) (Fin.cons (v-w) z) ∧ 0 ≤ v+w-(∑ i, z i) := by
  exact winning_pair_halfline u p q hu hw
    (fun i => pivotal_tail_reduced u p q hu hw i (he i)) z v w

-- Exact lattice image of the linear split map; no divisibility hypothesis
-- is hidden in a definition of a lattice point.
theorem split_lattice_image (Z xi h : ℤ) :
    (∃ v w : ℤ, xi = v-w ∧ h = v+w-Z) ↔ (h+Z+xi) % 2 = 0 := by
  constructor
  · rintro ⟨v, w, rfl, rfl⟩
    omega
  · intro he
    let v : ℤ := (h+Z+xi)/2
    refine ⟨v, v-xi, by ring, ?_⟩
    dsimp [v]
    omega

theorem split_lattice_unique (Z xi h v w v' w' : ℤ)
    (h1 : xi = v-w) (h2 : h = v+w-Z)
    (h3 : xi = v'-w') (h4 : h = v'+w'-Z) : v = v' ∧ w = w' := by
  constructor <;> omega

-- The original integer cone is the integral part of the original real cone.
def castVec {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ)

theorem evalR_castVec {d : ℕ} (s : Fin d → Bool) (x : Fin d → ℤ) :
    evalR s (castVec x) = (evalZ s x : ℝ) := by
  unfold evalR evalZ castVec
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : s i <;> simp [h]

theorem chamberZ_cast_iff {d : ℕ} (a x : Fin d → ℤ) :
    inChamberZ a x ↔ inChamberR a (castVec x) := by
  constructor
  · intro hx s hs
    rw [evalR_castVec]
    exact_mod_cast hx s hs
  · intro hx s hs
    have h := hx s hs
    rw [evalR_castVec] at h
    exact_mod_cast h

theorem castVec_cons {n : ℕ} (v : ℤ) (z : Fin n → ℤ) :
    castVec (Fin.cons v z) = Fin.cons (v : ℝ) (castVec z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [castVec]
  · simp [castVec]

theorem winning_pair_integer_halfline {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (he : ∀ i : Fin n, Pivotal (Fin.cons p (Fin.cons q u)) i.succ.succ)
    (z : Fin n → ℤ) (v w : ℤ) :
    inChamberZ (Fin.cons p (Fin.cons q u)) (Fin.cons v (Fin.cons w z)) ↔
      inChamberZ (Fin.cons (p-q) u) (Fin.cons (v-w) z) ∧ 0 ≤ v+w-(∑ i, z i) := by
  simp only [chamberZ_cast_iff, castVec_cons, Int.cast_sub]
  rw [winning_pair_halfline_of_pivotal u p q hu hw he]
  have hsum : (∑ i, castVec z i) = ((∑ i, z i) : ℝ) := by
    simp [castVec]
  rw [hsum]
  constructor
  · rintro ⟨hx, hh⟩
    exact ⟨hx, by exact_mod_cast hh⟩
  · rintro ⟨hx, hh⟩
    exact ⟨hx, by exact_mod_cast hh⟩

-- Even lattice point membership: uses the actual integer cone, not a
-- freely defined replacement monoid.
def evenChamber {d : ℕ} (a x : Fin d → ℤ) : Prop :=
  inChamberZ a x ∧ (∑ i, x i) % 2 = 0

theorem sum_consZ {n : ℕ} (v : ℤ) (z : Fin n → ℤ) :
    (∑ i, Fin.cons v z i) = v + ∑ i, z i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem even_split_membership {n : ℕ} (u : Fin n → ℤ) (p q : ℤ)
    (hu : ∀ i, 0 ≤ u i) (hw : (∑ i, u i) < p+q)
    (he : ∀ i : Fin n, Pivotal (Fin.cons p (Fin.cons q u)) i.succ.succ)
    (z : Fin n → ℤ) (v w : ℤ) :
    evenChamber (Fin.cons p (Fin.cons q u)) (Fin.cons v (Fin.cons w z)) ↔
      evenChamber (Fin.cons (p-q) u) (Fin.cons (v-w) z) ∧
      ∃ k : ℤ, 0 ≤ k ∧ v+w-(∑ i, z i) = 2*k := by
  unfold evenChamber
  rw [winning_pair_integer_halfline u p q hu hw he]
  simp only [sum_consZ]
  constructor
  · rintro ⟨⟨hx, hh⟩, hp⟩
    refine ⟨⟨hx, by omega⟩, (v+w-(∑ i, z i))/2, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨hx, hp⟩, k, hk, hh⟩
    exact ⟨⟨hx, by omega⟩, by omega⟩

-- A concrete winning-pair inequality (not a full normalized-cone test).
theorem majority_pair_winning :
    (∑ _i : Fin 1, (1 : ℤ)) < (1 : ℤ)+1 := by norm_num

#print axioms evalZ_negRow
#print axioms evalR_negRow
#print axioms evalR_flip_true
#print axioms pivotal_nonnegative
#print axioms evalZ_sum_parity
#print axioms odd_chamber_strict
#print axioms evalZ_cons
#print axioms evalR_cons
#print axioms row_cons_tail
#print axioms evalZ_head_tail
#print axioms evalR_head_tail
#print axioms evalZ_tail_bounds
#print axioms evalR_abs_lower
#print axioms evalR_minRow
#print axioms reduced_generic
#print axioms winning_pair_geometry
#print axioms winning_pair_halfline
#print axioms flipRow_cons_succ
#print axioms pivotal_tail_reduced
#print axioms winning_pair_halfline_of_pivotal
#print axioms split_lattice_image
#print axioms split_lattice_unique
#print axioms evalR_castVec
#print axioms chamberZ_cast_iff
#print axioms castVec_cons
#print axioms winning_pair_integer_halfline
#print axioms sum_consZ
#print axioms even_split_membership
#print axioms majority_pair_winning
end ThresholdGeometry
