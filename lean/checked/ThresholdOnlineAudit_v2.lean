import Mathlib

/-! Online audit bundle: candidate proofs only. The full rigidity statement is a definition, not a proved theorem. -/


-- ThresholdCore.lean

/-! Core arithmetic proof obligations of threshold_v8/paper.tex.
    This file is a candidate formalization, not a verified full paper. -/

set_option autoImplicit false

namespace ThresholdAudit

open scoped BigOperators

def total {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i

def upperRegion {d : ℕ} (x : Fin d → ℝ) : Prop :=
  0 < total x ∧ ∀ i, 2 * x i ≤ total x

def grade {d : ℕ} (v x : Fin d → ℝ) : ℝ := ∑ i, v i * x i

def admissible {d : ℕ} (v : Fin d → ℝ) : Prop :=
  ∃ a : ℝ, ∃ b : Fin d → ℝ,
    0 < a ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i) < 2 * a ∧
    ∀ i, v i = a - b i

-- Natural grading is a genuine instance, so the admissibility condition
-- is not an empty domain.
theorem natural_admissible (d : ℕ) : admissible (fun _ : Fin d => (1 : ℝ)) := by
  refine ⟨1, fun _ => 0, by norm_num, ?_, ?_, ?_⟩
  · intro i
    norm_num
  · simp <;> norm_num
  · intro i
    norm_num

-- Weighted upper bound used in the paper, with arbitrary real coordinates.
theorem weighted_upper {d : ℕ} (b x : Fin d → ℝ) (Q : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 2 * x i ≤ Q) :
    2 * (∑ i, b i * x i) ≤ (∑ i, b i) * Q := by
  calc
    2 * (∑ i, b i * x i) = ∑ i, 2 * (b i * x i) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i, b i * Q := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (hx i) (hb i)
      nlinarith
    _ = (∑ i, b i) * Q := by rw [Finset.sum_mul]

theorem grade_expand {d : ℕ} (v b x : Fin d → ℝ) (a : ℝ)
    (hv : ∀ i, v i = a - b i) :
    grade v x = a * total x - ∑ i, b i * x i := by
  unfold grade total
  simp only [hv, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem admissible_positive {d : ℕ} (v x : Fin d → ℝ)
    (hv : admissible v) (hx : upperRegion x) : 0 < grade v x := by
  obtain ⟨a, b, ha, hb, hB, hrepr⟩ := hv
  obtain ⟨hQ, hupper⟩ := hx
  have hbound := weighted_upper b x (total x) hb hupper
  have hstrict := mul_pos (sub_pos.mpr hB) hQ
  rw [grade_expand v b x a hrepr]
  nlinarith

-- Equivalent coefficient criterion, stated without a maximum operation.
-- This is the sufficient direction with an explicit upper bound m.
theorem admissible_of_bound {d : ℕ} (v : Fin d → ℝ) (m : ℝ)
    (hm : 0 < m) (hmax : ∀ i, v i ≤ m)
    (hsum : ((d : ℝ) - 2) * m < ∑ i, v i) : admissible v := by
  refine ⟨m, fun i => m - v i, hm, fun i => sub_nonneg.mpr (hmax i), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul] <;> nlinarith
  · intro i
    ring

-- Intrinsic coefficient condition (equivalent to using the maximum coefficient).
def coefficientTest {d : ℕ} (v : Fin d → ℝ) : Prop :=
  ∀ j, ((d : ℝ)-2)*v j < ∑ i, v i

theorem admissible_coeff_iff {d : ℕ} (v : Fin d → ℝ) (hd : 3 ≤ d) :
    admissible v ↔ coefficientTest v := by
  constructor
  · intro hv
    obtain ⟨a, b, ha, hb, hB, hrepr⟩ := hv
    have hs : (∑ i, v i) = (d : ℝ)*a - ∑ i, b i := by
      simp [hrepr, Finset.sum_sub_distrib, nsmul_eq_mul]
    intro j
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by
      have h : 2 ≤ d := by omega
      exact_mod_cast h
    have hmul : 0 ≤ ((d : ℝ)-2)*b j :=
      mul_nonneg (sub_nonneg.mpr hdR) (hb j)
    rw [hs, hrepr j]
    nlinarith
  · intro h
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ v hne
    have hmax' : ∀ i, v i ≤ v j := fun i => hmax i (Finset.mem_univ i)
    have hs : (∑ i, v i) ≤ (d : ℝ)*v j := by
      calc
        (∑ i, v i) ≤ ∑ _i : Fin d, v j :=
          Finset.sum_le_sum (fun i _ => hmax' i)
        _ = (d : ℝ)*v j := by simp [nsmul_eq_mul]
    have hjtest := h j
    have hm : 0 < v j := by nlinarith
    exact admissible_of_bound v (v j) hm hmax' hjtest

-- The extremal test vectors from Proposition admissible-test.
theorem coefficient_of_region_positive {d : ℕ} (v : Fin d → ℝ)
    (hd : 3 ≤ d) (h : ∀ x, upperRegion x → 0 < grade v x) :
    coefficientTest v := by
  intro j
  let x : Fin d → ℝ := fun i => 1 - if i = j then (d : ℝ)-2 else 0
  have hsum : total x = 2 := by
    change (∑ i : Fin d, ((1 : ℝ) - (if i = j then (d : ℝ) - 2 else 0))) = 2
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [nsmul_eq_mul] <;> ring
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by
    have h' : 2 ≤ d := by omega
    exact_mod_cast h'
  have hx : upperRegion x := by
    refine ⟨?_, ?_⟩
    · rw [hsum]
      norm_num
    · intro i
      rw [hsum]
      dsimp [x]
      split_ifs <;> linarith
  have hg := h x hx
  have hgrade : grade v x = (∑ i, v i) - ((d : ℝ)-2)*v j := by
    change (∑ i : Fin d, v i * (1 - if i = j then (d : ℝ)-2 else 0)) = _
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have heq (i : Fin d) :
        v i * (if i = j then (d : ℝ)-2 else 0) =
        (if i = j then v i * ((d : ℝ)-2) else 0) := by
      split_ifs <;> simp
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hgrade] at hg
  linarith

theorem admissible_region_iff {d : ℕ} (v : Fin d → ℝ) (hd : 3 ≤ d) :
    admissible v ↔ ∀ x, upperRegion x → 0 < grade v x := by
  constructor
  · intro hv x hx
    exact admissible_positive v x hv hx
  · intro h
    exact (admissible_coeff_iff v hd).2 (coefficient_of_region_positive v hd h)

-- Coordinate gap for the non-unit branch of signed-evaluation rigidity.
-- The coordinate upper bound is an explicit hypothesis from Theorem eval;
-- this theorem does not prove that geometric theorem.
theorem nonunit_degree_gap {d : ℕ} (b x : Fin d → ℝ) (a : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hB : (∑ i, b i) < 2 * a)
    (hQ : 3 ≤ total x)
    (hx : ∀ i, 2 * x i ≤ total x - 1) :
    a < a * total x - ∑ i, b i * x i := by
  have hbound := weighted_upper b x (total x - 1) hb hx
  have hstrict : 0 < (2 * a - ∑ i, b i) * (total x - 1) := by
    apply mul_pos
    · linarith
    · linarith
  nlinarith

-- Scalar certificates for the ordinary zero-slack lift A_j.
-- Q = old total, t = split coordinate, u = any unchanged coordinate.
theorem ordinary_upper_lift (Q t u : ℝ)
    (hQ : 0 < Q) (ht : 2*t ≤ Q) (hu : 2*u ≤ Q) :
    0 < 2*(Q-t) ∧
    2*u ≤ 2*(Q-t) ∧
    2*(Q/2) ≤ 2*(Q-t) ∧
    2*(Q/2-t) ≤ 2*(Q-t) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem zero_upper_lift (Q u : ℝ) (hQ : 0 < Q) (hu : 2*u ≤ Q) :
    0 < 2*Q ∧ 2*u ≤ 2*Q ∧ 2*(Q/2) ≤ 2*Q := by
  constructor
  · linarith
  constructor <;> linarith

-- The strict-balance persistence estimate in Lemma persist.
-- Integer w = old half-total, t = split coordinate, u = any retained coordinate.
theorem ordinary_domination (w t u : ℤ)
    (hw : 1 ≤ w) (ht0 : 0 ≤ t) (ht : t ≤ w-1)
    (hu0 : 0 ≤ u) (hu : u ≤ w-1) :
    0 < 2*w-t-1 ∧ 0 ≤ w-1 ∧ 0 ≤ w-t-1 ∧
    u ≤ 2*w-t-1 ∧ w-1 ≤ 2*w-t-1 ∧ w-t-1 ≤ 2*w-t-1 := by
  omega

theorem zero_domination (w u : ℤ)
    (hw : 1 ≤ w) (hu0 : 0 ≤ u) (hu : u ≤ w) :
    0 < 2*w-1 ∧ 0 ≤ w-1 ∧ u ≤ 2*w-1 ∧ w-1 ≤ 2*w-1 := by
  omega

-- Non-unit branch of the signed-evaluation induction, ordinary split.
theorem ordinary_signed_step (Q t u eps : ℝ)
    (hQ : 3 ≤ Q) (ht : 2*t ≤ Q-1) (hu : 2*u ≤ Q-1)
    (heps : eps = 1 ∨ eps = -1) :
    let Q' := 2*(Q-t)+eps
    let p := (Q+eps)/2
    let q := p-t
    3 ≤ Q' ∧ 2*u ≤ Q'-1 ∧ 2*p ≤ Q'-1 ∧ 2*q ≤ Q'-1 := by
  dsimp
  rcases heps with h | h <;> subst eps <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- The two possible signs of the old odd total in Theorem nocancel.
-- Both members of the new pair are handled by the same inequalities.
theorem birth_gap_positive (Q u : ℤ) (hQ : 1 ≤ Q) (hu : u ≤ Q) :
    0 < 2*Q ∧ 2*u ≤ 2*Q ∧ Q+1 ≤ 2*Q ∧ Q-1 ≤ 2*Q := by
  omega

theorem birth_gap_negative (Q u : ℤ) (hQ : Q ≤ -1) (hu : -u ≤ -Q) :
    0 < -(2*Q) ∧ -(2*u) ≤ -(2*Q) ∧ -(Q+1) ≤ -(2*Q) ∧
    -(Q-1) ≤ -(2*Q) := by
  omega

-- From an actual vector difference in U (or its negative) to noncancellation.
-- This uses a geometric certificate, not the desired inequality as a premise.
theorem noncancellation_certificate {d : ℕ} (v p r : Fin d → ℝ)
    (hv : admissible v)
    (hcert : upperRegion (fun i => p i-r i) ∨
             upperRegion (fun i => r i-p i)) : grade v p ≠ grade v r := by
  intro heq
  rcases hcert with hp | hr
  · have h := admissible_positive v (fun i => p i-r i) hv hp
    have hzero : grade v (fun i => p i-r i) = grade v p-grade v r := by
      unfold grade
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hzero, heq, sub_self] at h
    exact (lt_irrefl 0) h
  · have h := admissible_positive v (fun i => r i-p i) hv hr
    have hzero : grade v (fun i => r i-p i) = grade v r-grade v p := by
      unfold grade
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hzero, heq, sub_self] at h
    exact (lt_irrefl 0) h

-- Euler signatures: separate generators and relations at each index.
def signature (G R : ℕ → ℕ) (k : ℕ) : ℤ := (G k : ℤ) - (R k : ℤ)

theorem signature_count_unique (g r g' r' : ℕ)
    (h : (g : ℤ) - (r : ℤ) = (g' : ℤ) - (r' : ℤ))
    (hdis : g = 0 ∨ r = 0) (hdis' : g' = 0 ∨ r' = 0) :
    g = g' ∧ r = r' := by
  rcases hdis with hg | hr <;> rcases hdis' with hg' | hr' <;> omega

theorem recover_counts (G R G' R' : ℕ → ℕ)
    (h : signature G R = signature G' R')
    (hd : ∀ k, G k = 0 ∨ R k = 0)
    (hd' : ∀ k, G' k = 0 ∨ R' k = 0) : G = G' ∧ R = R' := by
  have hpoint (k : ℕ) : G k = G' k ∧ R k = R' k :=
    signature_count_unique (G k) (R k) (G' k) (R' k)
      (congrFun h k) (hd k) (hd' k)
  exact ⟨funext (fun k => (hpoint k).1), funext (fun k => (hpoint k).2)⟩

-- Prefix boundaries are uniquely recoverable from sorted positive free degrees.
def prefixSumNat (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSumNat a n + a n

theorem prefix_strict (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) :
    StrictMono (prefixSumNat a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [prefixSumNat]
  have hn := ha n
  omega

theorem recover_boundary (a : ℕ → ℕ) (ha : ∀ i, 0 < a i)
    (i j : ℕ) (h : prefixSumNat a i = prefixSumNat a j) : i = j :=
  (prefix_strict a ha).injective h

-- Dummy contribution at the distinguished index L+1.
-- No claim here that the signature formula has been derived from lattice counting.
def dummySignature (eta : ℕ → ℤ) (L k : ℕ) (j : ℕ) : ℤ :=
  eta j + (if j = (L+1)/2 then 2*(k : ℤ) else 0) -
    (if j = L+1 then (k : ℤ) else 0)

theorem recover_dummy_count (eta : ℕ → ℤ) (L k : ℕ)
    (hL : 1 ≤ L) (hcore : eta (L+1) = 0) :
    dummySignature eta L k (L+1) = -(k : ℤ) := by
  have hneq : L+1 ≠ (L+1)/2 := by omega
  simp [dummySignature, hneq, hcore]

-- Concrete, kernel-checkable regression examples, not general proofs.
theorem dummy_regression : dummySignature (fun _ => 0) 3 2 4 = -2 := by
  norm_num [dummySignature]
theorem prefix_regression : prefixSumNat (fun i => if i < 3 then 2 else 1) 3 = 6 := by
  norm_num [prefixSumNat]

#print axioms natural_admissible
#print axioms weighted_upper
#print axioms grade_expand
#print axioms admissible_positive
#print axioms admissible_of_bound
#print axioms admissible_coeff_iff
#print axioms coefficient_of_region_positive
#print axioms admissible_region_iff
#print axioms nonunit_degree_gap
#print axioms ordinary_upper_lift
#print axioms zero_upper_lift
#print axioms ordinary_domination
#print axioms zero_domination
#print axioms ordinary_signed_step
#print axioms birth_gap_positive
#print axioms birth_gap_negative
#print axioms noncancellation_certificate
#print axioms signature_count_unique
#print axioms recover_counts
#print axioms prefix_strict
#print axioms recover_boundary
#print axioms recover_dummy_count
#print axioms dummy_regression
#print axioms prefix_regression

end ThresholdAudit


-- OrderedReconstruction.lean

/-! Independent combinatorial reconstruction from finite signed multiplicities.
    Canonical data are sorted generator degrees, sorted relation degrees,
    and the free-prefix lengths. Finite Euler product uniqueness is also
    treated below by exact coefficients and induction. The passage from
    actual lattice-point monoids to these canonical data remains open. -/

set_option autoImplicit false

namespace ThresholdOrder

-- Direct definitions avoid reliance on a sorting algorithm or an external solver.
def occ : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: xs, k => (if a = k then 1 else 0) + occ xs k

def Desc : List ℕ → Prop
  | [] => True
  | a :: xs => (∀ b ∈ xs, b ≤ a) ∧ Desc xs

theorem occ_pos_iff_mem (xs : List ℕ) (k : ℕ) :
    0 < occ xs k ↔ k ∈ xs := by
  induction xs with
  | nil => simp [occ]
  | cons a xs ih =>
    by_cases h : a = k
    · subst a
      simp [occ] <;> omega
    · have h' : k ≠ a := Ne.symm h
      simp [occ, h, h', ih]

theorem head_bound (a : ℕ) (xs : List ℕ) (h : Desc (a :: xs))
    (k : ℕ) (hk : k ∈ a :: xs) : k ≤ a := by
  change (∀ b ∈ xs, b ≤ a) ∧ Desc xs at h
  simp only [List.mem_cons] at hk
  rcases hk with heq | hmem
  · omega
  · exact h.1 k hmem

-- A nonincreasing list is uniquely determined by all its multiplicities.
theorem desc_occ_unique (xs : List ℕ) :
    ∀ ys : List ℕ, Desc xs → Desc ys →
      (∀ k, occ xs k = occ ys k) → xs = ys := by
  induction xs with
  | nil =>
    intro ys hx hy h
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hb := (occ_pos_iff_mem (b :: bs) b).2 (by simp)
      have he := h b
      change 0 = occ (b :: bs) b at he
      omega
  | cons a xs ih =>
    intro ys hx hy h
    cases ys with
    | nil =>
      have ha := (occ_pos_iff_mem (a :: xs) a).2 (by simp)
      have he := h a
      change occ (a :: xs) a = 0 at he
      omega
    | cons b bs =>
      have ha : 0 < occ (a :: xs) a :=
        (occ_pos_iff_mem (a :: xs) a).2 (by simp)
      have hb : 0 < occ (b :: bs) b :=
        (occ_pos_iff_mem (b :: bs) b).2 (by simp)
      have ha' : a ∈ b :: bs := by
        apply (occ_pos_iff_mem (b :: bs) a).1
        rw [← h a]
        exact ha
      have hb' : b ∈ a :: xs := by
        apply (occ_pos_iff_mem (a :: xs) b).1
        rw [h b]
        exact hb
      have heq : a = b := le_antisymm
        (head_bound b bs hy a ha') (head_bound a xs hx b hb')
      subst b
      change (∀ c ∈ xs, c ≤ a) ∧ Desc xs at hx
      change (∀ c ∈ bs, c ≤ a) ∧ Desc bs at hy
      have htail (k : ℕ) : occ xs k = occ bs k := by
        have hh := h k
        simp only [occ] at hh
        omega
      have ht := ih bs hx.2 hy.2 htail
      exact congrArg (List.cons a) ht

-- Positive generator counts and negative relation counts cannot cancel.
def sig (G R : List ℕ) (k : ℕ) : ℤ := (occ G k : ℤ) - (occ R k : ℤ)

theorem count_split (g r g' r' : ℕ)
    (h : (g : ℤ) - (r : ℤ) = (g' : ℤ) - (r' : ℤ))
    (hd : g = 0 ∨ r = 0) (hd' : g' = 0 ∨ r' = 0) :
    g = g' ∧ r = r' := by
  rcases hd with hg | hr <;> rcases hd' with hg' | hr' <;> omega

theorem recover_sorted_lists (G R G' R' : List ℕ)
    (hG : Desc G) (hR : Desc R) (hG' : Desc G') (hR' : Desc R')
    (hd : ∀ k, occ G k = 0 ∨ occ R k = 0)
    (hd' : ∀ k, occ G' k = 0 ∨ occ R' k = 0)
    (h : sig G R = sig G' R') : G = G' ∧ R = R' := by
  have hpoint (k : ℕ) : occ G k = occ G' k ∧ occ R k = occ R' k :=
    count_split (occ G k) (occ R k) (occ G' k) (occ R' k)
      (congrFun h k) (hd k) (hd' k)
  exact ⟨desc_occ_unique G G' hG hG' (fun k => (hpoint k).1),
    desc_occ_unique R R' hR hR' (fun k => (hpoint k).2)⟩

-- A finite prefix sum. The bound on the cut is essential for injectivity.
def cutSum : List ℕ → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | a :: xs, n + 1 => a + cutSum xs n

theorem cutSum_pos (xs : List ℕ) (hp : ∀ a ∈ xs, 0 < a)
    (i : ℕ) (hi : i ≤ xs.length) (hi0 : 0 < i) : 0 < cutSum xs i := by
  cases xs with
  | nil =>
    simp at hi
    omega
  | cons a xs =>
    have ha := hp a (by simp)
    cases i with
    | zero => omega
    | succ i =>
      simp only [cutSum]
      omega

theorem cutSum_unique (xs : List ℕ) :
    (∀ a ∈ xs, 0 < a) → ∀ i j : ℕ,
    i ≤ xs.length → j ≤ xs.length → cutSum xs i = cutSum xs j → i = j := by
  induction xs with
  | nil =>
    intro hp i j hi hj h
    simp at hi hj
    omega
  | cons a xs ih =>
    intro hp i j hi hj h
    have hp' : ∀ b ∈ xs, 0 < b := by
      intro b hb
      exact hp b (by simp [hb])
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hh := cutSum_pos (a :: xs) hp (j+1) hj (by omega)
        simp only [cutSum] at h
        change 0 < a + cutSum xs j at hh
        omega
    | succ i =>
      cases j with
      | zero =>
        have hh := cutSum_pos (a :: xs) hp (i+1) hi (by omega)
        simp only [cutSum] at h
        change 0 < a + cutSum xs i at hh
        omega
      | succ j =>
        have hi' : i ≤ xs.length := by
          simpa using hi
        have hj' : j ≤ xs.length := by
          simpa using hj
        have hh : cutSum xs i = cutSum xs j := by
          simp only [cutSum] at h
          omega
        exact congrArg Nat.succ (ih hp' i j hi' hj' hh)

theorem cuts_unique (free : List ℕ) (hp : ∀ a ∈ free, 0 < a)
    (xs : List ℕ) : ∀ ys : List ℕ,
      (∀ i ∈ xs, i ≤ free.length) → (∀ j ∈ ys, j ≤ free.length) →
      xs.map (cutSum free) = ys.map (cutSum free) → xs = ys := by
  induction xs with
  | nil =>
    intro ys hx hy h
    cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a xs ih =>
    intro ys hx hy h
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons] at h
      injection h with hhead htail
      have heq := cutSum_unique free hp a b (hx a (by simp)) (hy b (by simp)) hhead
      have hx' : ∀ i ∈ xs, i ≤ free.length := by
        intro i hi
        exact hx i (by simp [hi])
      have hy' : ∀ j ∈ bs, j ≤ free.length := by
        intro j hj
        exact hy j (by simp [hj])
      have ht := ih bs hx' hy' htail
      rw [heq, ht]

-- Consecutive pairs in descending order have these relation degrees.
def pairSums : List ℕ → List ℕ
  | a :: b :: xs => (a + b) :: pairSums xs
  | _ => []

structure OrderedData where
  generators : List ℕ
  relations : List ℕ
  cuts : List ℕ
  deriving DecidableEq

def OrderedData.free (A : OrderedData) : List ℕ :=
  A.generators.drop (2 * A.relations.length)

def OrderedData.signature (A : OrderedData) : ℕ → ℤ := sig A.generators A.relations

-- These are canonical-data conditions, not assumptions of equality or uniqueness.
-- Pair and prefix order is the descending order of relation degrees.
structure OrderedData.Valid (A : OrderedData) : Prop where
  genDesc : Desc A.generators
  relDesc : Desc A.relations
  positive : ∀ a ∈ A.generators, 0 < a
  relationPositive : ∀ a ∈ A.relations, 0 < a
  freePositive : ∀ a ∈ A.free, 0 < a
  disjoint : ∀ k, occ A.generators k = 0 ∨ occ A.relations k = 0
  enoughGenerators : 2 * A.relations.length ≤ A.generators.length
  pairDegrees : pairSums (A.generators.take (2 * A.relations.length)) = A.relations
  cutsInRange : ∀ i ∈ A.cuts, i ≤ A.free.length
  prefixDegrees : A.cuts.map (cutSum A.free) = A.relations

-- Main result of this file: canonical presentation data are determined by eta.
-- No geometric rigidity statement is used here.
theorem reconstruct_ordered_data (A B : OrderedData)
    (hA : A.Valid) (hB : B.Valid) (hSig : A.signature = B.signature) : A = B := by
  obtain ⟨hgen, hrel⟩ := recover_sorted_lists A.generators A.relations
    B.generators B.relations hA.genDesc hA.relDesc hB.genDesc hB.relDesc
    hA.disjoint hB.disjoint hSig
  have hf : A.free = B.free := by
    unfold OrderedData.free
    rw [hgen, hrel]
  have hmap : A.cuts.map (cutSum A.free) = B.cuts.map (cutSum A.free) := by
    calc
      A.cuts.map (cutSum A.free) = A.relations := hA.prefixDegrees
      _ = B.relations := hrel
      _ = B.cuts.map (cutSum B.free) := hB.prefixDegrees.symm
      _ = B.cuts.map (cutSum A.free) := by rw [hf]
  have hBbound (i : ℕ) (hi : i ∈ B.cuts) : i ≤ A.free.length := by
    rw [hf]
    exact hB.cutsInRange i hi
  have hcuts := cuts_unique A.free hA.freePositive A.cuts B.cuts hA.cutsInRange hBbound hmap
  cases A with
  | mk ag ar ac =>
    cases B with
    | mk bg br bc =>
      change ag = bg at hgen
      change ar = br at hrel
      change ac = bc at hcuts
      subst bg
      subst br
      subst bc
      rfl

-- Finite Euler products, represented by their exact coefficient sequences.
-- Multiplication by 1-u^k acts by the following difference operator.
def shiftSub (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - if k ≤ n then f (n-k) else 0

def factorCoeffs : List ℕ → (ℕ → ℤ)
  | [] => fun n => if n = 0 then 1 else 0
  | k :: xs => shiftSub k (factorCoeffs xs)

theorem shiftSub_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (shiftSub k) := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : shiftSub k f n = shiftSub k g n := congrFun h n
    by_cases hkn : k ≤ n
    · have hlt : n-k < n := by omega
      have hp := ih (n-k) hlt
      simp only [shiftSub, if_pos hkn] at hn
      rw [hp] at hn
      omega
    · simpa [shiftSub, hkn] using hn

theorem shiftSub_comm (a b : ℕ) (f : ℕ → ℤ) :
    shiftSub a (shiftSub b f) = shiftSub b (shiftSub a f) := by
  funext n
  by_cases ha : a ≤ n
  · by_cases hb : b ≤ n
    · by_cases hab : a+b ≤ n
      · have h1 : b ≤ n-a := by omega
        have h2 : a ≤ n-b := by omega
        have hsub : n-a-b = n-b-a := by omega
        simp only [shiftSub, if_pos ha, if_pos hb, if_pos h1, if_pos h2]
        rw [hsub]
        ring
      · have h1 : ¬ b ≤ n-a := by omega
        have h2 : ¬ a ≤ n-b := by omega
        simp only [shiftSub, if_pos ha, if_pos hb, if_neg h1, if_neg h2]
        ring
    · have h1 : ¬ b ≤ n-a := by omega
      simp [shiftSub, ha, hb, h1]
  · by_cases hb : b ≤ n
    · have h2 : ¬ a ≤ n-b := by omega
      simp [shiftSub, ha, hb, h2]
    · simp [shiftSub, ha, hb]

theorem factorCoeffs_zero (xs : List ℕ) (hp : ∀ k ∈ xs, 0 < k) :
    factorCoeffs xs 0 = 1 := by
  induction xs with
  | nil => simp [factorCoeffs]
  | cons a xs ih =>
    have ha := hp a (by simp)
    have hp' : ∀ k ∈ xs, 0 < k := by
      intro k hk
      exact hp k (by simp [hk])
    have hn : ¬ a ≤ 0 := by omega
    simp [factorCoeffs, shiftSub, hn, ih hp']

-- At a positive least candidate degree, the coefficient is minus its count.
theorem coeff_at_min (xs : List ℕ) (n : ℕ) (hn : 0 < n)
    (hm : ∀ k ∈ xs, n ≤ k) : factorCoeffs xs n = -(occ xs n : ℤ) := by
  induction xs with
  | nil =>
    have hne : n ≠ 0 := by omega
    simp [factorCoeffs, occ, hne]
  | cons a xs ih =>
    have hna := hm a (by simp)
    have hm' : ∀ k ∈ xs, n ≤ k := by
      intro k hk
      exact hm k (by simp [hk])
    have htail := ih hm'
    by_cases he : a = n
    · subst a
      have hz := factorCoeffs_zero xs (fun k hk => by
        have hnk := hm' k hk
        omega)
      simp [factorCoeffs, shiftSub, occ, htail, hz] <;> omega
    · have hgt : ¬ a ≤ n := by omega
      simp [factorCoeffs, shiftSub, occ, he, hgt, htail]

-- Insertion sort is defined here so that its coefficient invariance is proved,
-- rather than trusting a separate implementation of sorting.
def Asc : List ℕ → Prop
  | [] => True
  | a :: xs => (∀ k ∈ xs, a ≤ k) ∧ Asc xs

def insertAsc (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: xs => if a ≤ b then a :: b :: xs else b :: insertAsc a xs

def sortAsc : List ℕ → List ℕ
  | [] => []
  | a :: xs => insertAsc a (sortAsc xs)

theorem insert_mem (a k : ℕ) (xs : List ℕ) :
    k ∈ insertAsc a xs ↔ k = a ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertAsc]
  | cons b xs ih =>
    by_cases hab : a ≤ b
    · simp [insertAsc, hab]
    · simp only [insertAsc, if_neg hab, List.mem_cons, ih]
      tauto

theorem occ_insertAsc (a k : ℕ) (xs : List ℕ) :
    occ (insertAsc a xs) k = (if a = k then 1 else 0) + occ xs k := by
  induction xs with
  | nil => simp [insertAsc, occ]
  | cons b xs ih =>
    by_cases hab : a ≤ b
    · simp [insertAsc, hab, occ]
    · simp [insertAsc, hab, occ, ih] <;> omega

theorem insert_sorted (a : ℕ) (xs : List ℕ) : Asc xs → Asc (insertAsc a xs) := by
  induction xs with
  | nil =>
    intro h
    simp [insertAsc, Asc]
  | cons b xs ih =>
    intro h
    change (∀ k ∈ xs, b ≤ k) ∧ Asc xs at h
    by_cases hab : a ≤ b
    · simp only [insertAsc, if_pos hab]
      change (∀ k ∈ b :: xs, a ≤ k) ∧ Asc (b :: xs)
      refine ⟨?_, h⟩
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with he | hk
      · subst k
        exact hab
      · exact le_trans hab (h.1 k hk)
    · simp only [insertAsc, if_neg hab]
      change (∀ k ∈ insertAsc a xs, b ≤ k) ∧ Asc (insertAsc a xs)
      refine ⟨?_, ih h.2⟩
      intro k hk
      rcases (insert_mem a k xs).1 hk with he | hm
      · omega
      · exact h.1 k hm

theorem factor_insert (a : ℕ) (xs : List ℕ) :
    factorCoeffs (insertAsc a xs) = shiftSub a (factorCoeffs xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases hab : a ≤ b
    · simp [insertAsc, hab, factorCoeffs]
    · simp only [insertAsc, if_neg hab, factorCoeffs, ih]
      exact shiftSub_comm b a (factorCoeffs xs)

theorem sort_occ (xs : List ℕ) (k : ℕ) : occ (sortAsc xs) k = occ xs k := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sortAsc, occ_insertAsc, occ, ih]

theorem sort_factor (xs : List ℕ) : factorCoeffs (sortAsc xs) = factorCoeffs xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sortAsc, factor_insert, factorCoeffs, ih]

theorem sort_sorted (xs : List ℕ) : Asc (sortAsc xs) := by
  induction xs with
  | nil => simp [sortAsc, Asc]
  | cons a xs ih => exact insert_sorted a (sortAsc xs) ih

theorem sort_positive (xs : List ℕ) (hp : ∀ k ∈ xs, 0 < k) :
    ∀ k ∈ sortAsc xs, 0 < k := by
  intro k hk
  apply hp k
  apply (occ_pos_iff_mem xs k).1
  rw [← sort_occ xs k]
  exact (occ_pos_iff_mem (sortAsc xs) k).2 hk

theorem asc_head_bound (a : ℕ) (xs : List ℕ) (h : Asc (a :: xs))
    (k : ℕ) (hk : k ∈ a :: xs) : a ≤ k := by
  change (∀ b ∈ xs, a ≤ b) ∧ Asc xs at h
  simp only [List.mem_cons] at hk
  rcases hk with he | hm
  · omega
  · exact h.1 k hm

theorem first_le_of_factor_eq (a b : ℕ) (xs ys : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hA : Asc (a :: xs)) (hB : Asc (b :: ys))
    (he : factorCoeffs (a :: xs) = factorCoeffs (b :: ys)) : a ≤ b := by
  by_contra hnot
  have hba : b < a := by omega
  have hmA : ∀ k ∈ a :: xs, b ≤ k := by
    intro k hk
    exact le_trans (le_of_lt hba) (asc_head_bound a xs hA k hk)
  have hmB : ∀ k ∈ b :: ys, b ≤ k := fun k hk => asc_head_bound b ys hB k hk
  have hz : occ (a :: xs) b = 0 := by
    by_contra hn
    have hp : 0 < occ (a :: xs) b := by omega
    have hm := (occ_pos_iff_mem (a :: xs) b).1 hp
    have hc := asc_head_bound a xs hA b hm
    omega
  have hp : 0 < occ (b :: ys) b :=
    (occ_pos_iff_mem (b :: ys) b).2 (by simp)
  have hca := coeff_at_min (a :: xs) b hb hmA
  have hcb := coeff_at_min (b :: ys) b hb hmB
  have hh := congrFun he b
  omega

-- The least degree identifies the first factor, which can then be cancelled.
theorem factor_sorted_unique (xs : List ℕ) :
    ∀ ys : List ℕ, Asc xs → Asc ys →
      (∀ k ∈ xs, 0 < k) → (∀ k ∈ ys, 0 < k) →
      factorCoeffs xs = factorCoeffs ys → xs = ys := by
  induction xs with
  | nil =>
    intro ys hA hB hpA hpB he
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hb := hpB b (by simp)
      have hm : ∀ k ∈ b :: ys, b ≤ k := fun k hk => asc_head_bound b ys hB k hk
      have hc := coeff_at_min (b :: ys) b hb hm
      have hp : 0 < occ (b :: ys) b := (occ_pos_iff_mem (b :: ys) b).2 (by simp)
      have hne : b ≠ 0 := by omega
      have hh := congrFun he b
      have hz : factorCoeffs [] b = 0 := by simp [factorCoeffs, hne]
      rw [hz] at hh
      omega
  | cons a xs ih =>
    intro ys hA hB hpA hpB he
    cases ys with
    | nil =>
      have ha := hpA a (by simp)
      have hm : ∀ k ∈ a :: xs, a ≤ k := fun k hk => asc_head_bound a xs hA k hk
      have hc := coeff_at_min (a :: xs) a ha hm
      have hp : 0 < occ (a :: xs) a := (occ_pos_iff_mem (a :: xs) a).2 (by simp)
      have hne : a ≠ 0 := by omega
      have hh := congrFun he a
      have hz : factorCoeffs [] a = 0 := by simp [factorCoeffs, hne]
      rw [hz] at hh
      omega
    | cons b ys =>
      have ha := hpA a (by simp)
      have hb := hpB b (by simp)
      have hab : a = b := le_antisymm
        (first_le_of_factor_eq a b xs ys ha hb hA hB he)
        (first_le_of_factor_eq b a ys xs hb ha hB hA he.symm)
      subst b
      have htail : factorCoeffs xs = factorCoeffs ys :=
        shiftSub_injective a ha (by simpa only [factorCoeffs] using he)
      change (∀ k ∈ xs, a ≤ k) ∧ Asc xs at hA
      change (∀ k ∈ ys, a ≤ k) ∧ Asc ys at hB
      have hpA' : ∀ k ∈ xs, 0 < k := by
        intro k hk
        exact hpA k (by simp [hk])
      have hpB' : ∀ k ∈ ys, 0 < k := by
        intro k hk
        exact hpB k (by simp [hk])
      exact congrArg (List.cons a) (ih ys hA.2 hB.2 hpA' hpB' htail)

-- No order assumption remains in this finite Euler product uniqueness theorem.
theorem factor_product_counts (xs ys : List ℕ)
    (hpA : ∀ k ∈ xs, 0 < k) (hpB : ∀ k ∈ ys, 0 < k)
    (he : factorCoeffs xs = factorCoeffs ys) : ∀ k, occ xs k = occ ys k := by
  have hsort : factorCoeffs (sortAsc xs) = factorCoeffs (sortAsc ys) := by
    simpa only [sort_factor] using he
  have hs := factor_sorted_unique (sortAsc xs) (sortAsc ys)
    (sort_sorted xs) (sort_sorted ys) (sort_positive xs hpA) (sort_positive ys hpB) hsort
  intro k
  calc
    occ xs k = occ (sortAsc xs) k := (sort_occ xs k).symm
    _ = occ (sortAsc ys) k := by rw [hs]
    _ = occ ys k := sort_occ ys k

theorem occ_append (xs ys : List ℕ) (k : ℕ) :
    occ (xs ++ ys) k = occ xs k + occ ys k := by
  induction xs with
  | nil => simp [occ]
  | cons a xs ih => simp [occ, ih, Nat.add_assoc]

-- Equality after cross multiplication gives equality of signed exponent counts.
theorem ratio_signature_unique (G R G' R' : List ℕ)
    (hpG : ∀ k ∈ G, 0 < k) (hpR : ∀ k ∈ R, 0 < k)
    (hpG' : ∀ k ∈ G', 0 < k) (hpR' : ∀ k ∈ R', 0 < k)
    (hcross : factorCoeffs (R ++ G') = factorCoeffs (R' ++ G)) :
    sig G R = sig G' R' := by
  have hpA : ∀ k ∈ R ++ G', 0 < k := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with h | h
    · exact hpR k h
    · exact hpG' k h
  have hpB : ∀ k ∈ R' ++ G, 0 < k := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with h | h
    · exact hpR' k h
    · exact hpG k h
  funext k
  have hh := factor_product_counts (R ++ G') (R' ++ G) hpA hpB hcross k
  simp only [occ_append] at hh
  unfold sig
  omega

-- This proves the finite product reconstruction result at presentation-data level.
-- The theorem makes no reference to geometric chambers or their desired rigidity.
theorem reconstruct_from_cross_products (A B : OrderedData)
    (hA : A.Valid) (hB : B.Valid)
    (hcross : factorCoeffs (A.relations ++ B.generators) =
      factorCoeffs (B.relations ++ A.generators)) : A = B := by
  apply reconstruct_ordered_data A B hA hB
  exact ratio_signature_unique A.generators A.relations B.generators B.relations
    hA.positive hA.relationPositive hB.positive hB.relationPositive hcross

-- A concrete valid presentation: this also supplies a nonvacuity witness
-- for the assumptions of the reconstruction theorems.
def sampleData : OrderedData := ⟨[3,3,2,2,2,1], [6], [3]⟩

theorem sample_valid : sampleData.Valid := by
  constructor
  · change Desc [3,3,2,2,2,1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro k hk
      simp at hk <;> omega
  · change Desc [6]
    simp [Desc]
  · intro k hk
    change k ∈ [3,3,2,2,2,1] at hk
    simp at hk
    omega
  · intro k hk
    change k ∈ [6] at hk
    simp at hk
    omega
  · intro k hk
    change k ∈ [2,2,2,1] at hk
    simp at hk
    omega
  · intro k
    by_cases hk : k = 6
    · subst k
      left
      rfl
    · right
      change occ [6] k = 0
      simp [occ, Ne.symm hk]
  · norm_num [sampleData]
  · rfl
  · intro k hk
    change k ∈ [3] at hk
    change k ≤ 4
    simp at hk
    omega
  · rfl

-- The five-dimensional example of the paper, checked as finite arithmetic.
theorem sample_prefix : cutSum [2,2,2,1] 3 = 6 := by norm_num [cutSum]
theorem sample_pairs : pairSums [3,3] = [6] := by rfl
theorem sample_positive_count : sig [3,3,2,2,2,1] [6] 3 = 2 := by norm_num [sig, occ]
theorem sample_negative_count : sig [3,3,2,2,2,1] [6] 6 = -1 := by norm_num [sig, occ]

#print axioms occ_pos_iff_mem
#print axioms head_bound
#print axioms desc_occ_unique
#print axioms count_split
#print axioms recover_sorted_lists
#print axioms cutSum_pos
#print axioms cutSum_unique
#print axioms cuts_unique
#print axioms reconstruct_ordered_data
#print axioms shiftSub_injective
#print axioms shiftSub_comm
#print axioms factorCoeffs_zero
#print axioms coeff_at_min
#print axioms insert_mem
#print axioms occ_insertAsc
#print axioms insert_sorted
#print axioms factor_insert
#print axioms sort_occ
#print axioms sort_factor
#print axioms sort_sorted
#print axioms sort_positive
#print axioms asc_head_bound
#print axioms first_le_of_factor_eq
#print axioms factor_sorted_unique
#print axioms factor_product_counts
#print axioms occ_append
#print axioms ratio_signature_unique
#print axioms reconstruct_from_cross_products
#print axioms sample_valid
#print axioms sample_prefix
#print axioms sample_pairs
#print axioms sample_positive_count
#print axioms sample_negative_count

end ThresholdOrder


-- ThresholdStatement.lean

/-! Explicit target statement of v8 natural-norm rigidity.
    This file intentionally contains a definition of the open formalization
    target, NOT a theorem asserting that the target has been proved. -/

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

#check NaturalRigidityStatement
#print NaturalRigidityStatement
#print axioms NaturalRigidityStatement

end ThresholdTarget
