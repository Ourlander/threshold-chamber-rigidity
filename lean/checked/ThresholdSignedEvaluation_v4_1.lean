import Mathlib

set_option autoImplicit false

/-! Candidate formalization of the recursive facet-evaluation induction.
    Lists encode real vectors and row evaluations. The recursive relation
    records the actual evaluation formulas, NOT the rigidity conclusion.
    The bridge from arbitrary reachable chambers to this relation is separate. -/
namespace ThresholdSignedV4

def IsSign (a : ℝ) : Prop := a = 1 ∨ a = -1
def AllSign (r : List ℝ) : Prop := ∀ a ∈ r, IsSign a
def AllZero (r : List ℝ) : Prop := ∀ a ∈ r, a = 0

def UnitAt (s : ℝ) (x : List ℝ) : Prop :=
  s * x.sum = 1 ∧ ∀ a ∈ x, s*a = 0 ∨ s*a = 1

def HighAt (s : ℝ) (x : List ℝ) : Prop :=
  3 ≤ s * x.sum ∧ ∀ a ∈ x, 2*s*a ≤ s*x.sum - 1

def Good (x : List ℝ) : Prop :=
  ∃ s : ℝ, IsSign s ∧ (UnitAt s x ∨ HighAt s x)

theorem sign_neg {s : ℝ} (h : IsSign s) : IsSign (-s) := by
  rcases h with h | h <;> rw [h] <;> norm_num [IsSign]

theorem sign_mul {s t : ℝ} (hs : IsSign s) (ht : IsSign t) : IsSign (s*t) := by
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    rw [hs, ht] <;> norm_num [IsSign]

theorem sum_nonneg_scaled (s : ℝ) (xs : List ℝ)
    (h : ∀ a ∈ xs, 0 ≤ s*a) : 0 ≤ s*xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, mul_add]
    linarith

theorem member_le_sum_scaled (s a : ℝ) (xs : List ℝ)
    (h : ∀ b ∈ xs, 0 ≤ s*b) (ha : a ∈ xs) : s*a ≤ s*xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hb := h b (by simp)
    have ht : ∀ t ∈ xs, 0 ≤ s*t := fun t hm => h t (by simp [hm])
    simp only [List.sum_cons, mul_add]
    rcases List.mem_cons.mp ha with hEq | hm
    · rw [hEq]
      linarith [sum_nonneg_scaled s xs ht]
    · linarith [ih ht hm]

theorem sum_of_all_zero (xs : List ℝ) (h : AllZero xs) : xs.sum = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp [ha, ht]

theorem unit_tail_zero (s : ℝ) (xs : List ℝ)
    (h : ∀ a ∈ xs, s*a = 0 ∨ s*a = 1) (hs : s*xs.sum = 0) :
    ∀ a ∈ xs, s*a = 0 := by
  intro a ha
  have hnon : ∀ b ∈ xs, 0 ≤ s*b := by
    intro b hb
    rcases h b hb with he | he <;> linarith
  have hle := member_le_sum_scaled s a xs hnon ha
  linarith [hnon a ha]

theorem unit_pair (s p q : ℝ) (z : List ℝ) (hs : IsSign s)
    (ht : s*p+s*q+s*z.sum=1) (hp : s*p=0 ∨ s*p=1)
    (hq : s*q=0 ∨ s*q=1) (hz : ∀ a ∈ z, s*a=0 ∨ s*a=1) :
    Good (p :: q :: z) := by
  refine ⟨s, hs, Or.inl ⟨?_, ?_⟩⟩
  · simp only [List.sum_cons, mul_add]
    linarith
  · intro a ha
    rcases List.mem_cons.mp ha with he | ha
    · simpa [he] using hp
    · rcases List.mem_cons.mp ha with he | ha
      · simpa [he] using hq
      · exact hz a ha

theorem high_pair (s p q : ℝ) (z : List ℝ) (hs : IsSign s)
    (ht : 3 ≤ s*p+s*q+s*z.sum)
    (hp : 2*s*p ≤ s*p+s*q+s*z.sum-1)
    (hq : 2*s*q ≤ s*p+s*q+s*z.sum-1)
    (hz : ∀ a ∈ z, 2*s*a ≤ s*p+s*q+s*z.sum-1) :
    Good (p :: q :: z) := by
  refine ⟨s, hs, Or.inr ⟨?_, ?_⟩⟩
  · simp only [List.sum_cons, mul_add]
    linarith
  · intro a ha
    simp only [List.sum_cons, mul_add]
    rcases List.mem_cons.mp ha with he | ha
    · rw [he]; linarith
    · rcases List.mem_cons.mp ha with he | ha
      · rw [he]; linarith
      · linarith [hz a ha]

-- Majority-three, using all eight actual row sign patterns.
theorem base_good (a b c : ℝ)
    (h1 : IsSign (-a+b+c)) (h2 : IsSign (a-b+c))
    (h3 : IsSign (a+b-c)) : Good [a,b,c] := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3
  · exact high_pair 1 a b [c] (Or.inl rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          simp only [List.sum_cons, List.sum_nil]
          linarith)
  · exact unit_pair 1 a b [c] (Or.inl rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by left; linarith)
      (by left; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          right; linarith)
  · exact unit_pair 1 a b [c] (Or.inl rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by left; linarith)
      (by right; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          left; linarith)
  · exact unit_pair (-1) a b [c] (Or.inr rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by right; linarith)
      (by left; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          left; linarith)
  · exact unit_pair 1 a b [c] (Or.inl rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by right; linarith)
      (by left; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          left; linarith)
  · exact unit_pair (-1) a b [c] (Or.inr rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by left; linarith)
      (by right; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          left; linarith)
  · exact unit_pair (-1) a b [c] (Or.inr rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by left; linarith)
      (by left; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          right; linarith)
  · exact high_pair (-1) a b [c] (Or.inr rfl)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
      (by intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst t
          simp only [List.sum_cons, List.sum_nil]
          linarith)

-- All unit and nonunit cases, for a split of the first coordinate.
theorem ordinary_good (p q : ℝ) (z : List ℝ)
    (old : Good ((p-q) :: z)) (he : IsSign (p+q-z.sum)) :
    Good (p :: q :: z) := by
  obtain ⟨s, hs, hu | hh⟩ := old
  all_goals
    have he' := sign_mul hs he
    unfold IsSign at he'
    simp only [mul_sub, mul_add] at he'
  · have htot := hu.1
    simp only [List.sum_cons, mul_add, mul_sub] at htot
    have hb := hu.2 (p-q) (by simp)
    simp only [mul_sub] at hb
    have hz : ∀ a ∈ z, s*a=0 ∨ s*a=1 := fun a ha => hu.2 a (by simp [ha])
    rcases hb with hb | hb <;> rcases he' with he' | he'
    · apply high_pair s p q z hs <;> try linarith
      intro a ha
      rcases hz a ha with h | h <;> linarith
    · exact unit_pair s p q z hs (by linarith) (Or.inl (by linarith))
        (Or.inl (by linarith)) hz
    · exact unit_pair s p q z hs (by linarith) (Or.inr (by linarith))
        (Or.inl (by linarith)) hz
    · have hz0 := unit_tail_zero s z hz (by linarith)
      apply unit_pair (-s) p q z (sign_neg hs)
      · simp only [neg_mul]; linarith
      · left; simp only [neg_mul]; linarith
      · right; simp only [neg_mul]; linarith
      · intro a ha; left; simp only [neg_mul]; linarith [hz0 a ha]
  · have htot := hh.1
    simp only [List.sum_cons, mul_add, mul_sub] at htot
    -- Normalize 2*s*(p-q) as well.
    have hb' : 2*(s*p-s*q) ≤ s*p-s*q+s*z.sum-1 := by
      calc
        2*(s*p-s*q) = 2*s*(p-q) := by ring
        _ ≤ s*p-s*q+s*z.sum-1 := by
          have h := hh.2 (p-q) (by simp)
          simp only [List.sum_cons, mul_add, mul_sub] at h
          linarith
    have hz : ∀ a ∈ z, 2*s*a ≤ s*p-s*q+s*z.sum-1 := by
      intro a ha
      simpa only [List.sum_cons, mul_add, mul_sub] using hh.2 a (by simp [ha])
    rcases he' with he' | he' <;>
      apply high_pair s p q z hs <;> try linarith
    all_goals
      intro a ha
      linarith [hz a ha]

-- Zero split with zero difference coordinate.
theorem zero_good (p q : ℝ) (z : List ℝ) (hpq : p-q=0)
    (old : Good z) (he : IsSign (p+q-z.sum)) : Good (p :: q :: z) := by
  obtain ⟨s, hs, hu | hh⟩ := old
  all_goals
    have hpq' : s*p-s*q=0 := by
      rw [← mul_sub, hpq, mul_zero]
    have he' := sign_mul hs he
    unfold IsSign at he'
    simp only [mul_sub, mul_add] at he'
  · have ht := hu.1
    rcases he' with he' | he'
    · apply high_pair s p q z hs <;> try linarith
      intro a ha
      rcases hu.2 a ha with h | h <;> linarith
    · exact unit_pair s p q z hs (by linarith) (Or.inl (by linarith))
        (Or.inl (by linarith)) hu.2
  · have ht := hh.1
    rcases he' with he' | he' <;>
      apply high_pair s p q z hs <;> try linarith
    all_goals
      intro a ha
      linarith [hh.2 a ha]

-- The other dummy branch: old vector zero, difference coordinate a signed unit.
theorem zero_from_zero (p q : ℝ) (z : List ℝ) (hz : AllZero z)
    (hpq : IsSign (p-q)) (he : IsSign (p+q-z.sum)) : Good (p :: q :: z) := by
  have ht := sum_of_all_zero z hz
  rcases hpq with hpq | hpq <;> rcases he with he | he
  · exact unit_pair 1 p q z (Or.inl rfl) (by linarith)
      (Or.inr (by linarith)) (Or.inl (by linarith))
      (fun a ha => Or.inl (by rw [hz a ha]; ring))
  · exact unit_pair (-1) p q z (Or.inr rfl) (by linarith)
      (Or.inl (by linarith)) (Or.inr (by linarith))
      (fun a ha => Or.inl (by rw [hz a ha]; ring))
  · exact unit_pair 1 p q z (Or.inl rfl) (by linarith)
      (Or.inl (by linarith)) (Or.inr (by linarith))
      (fun a ha => Or.inl (by rw [hz a ha]; ring))
  · exact unit_pair (-1) p q z (Or.inr rfl) (by linarith)
      (Or.inr (by linarith)) (Or.inl (by linarith))
      (fun a ha => Or.inl (by rw [hz a ha]; ring))

theorem good_perm {x y : List ℝ} (h : x.Perm y) (hx : Good x) : Good y := by
  obtain ⟨s, hs, hu | hh⟩ := hx
  · refine ⟨s, hs, Or.inl ⟨?_, ?_⟩⟩
    · rw [← h.sum_eq]; exact hu.1
    · intro a ha; exact hu.2 a (h.mem_iff.mpr ha)
  · refine ⟨s, hs, Or.inr ⟨?_, ?_⟩⟩
    · rw [← h.sum_eq]; exact hh.1
    · intro a ha; rw [← h.sum_eq]; exact hh.2 a (h.mem_iff.mpr ha)

-- Evaluation of an actual recursively built row system; relabel changes
-- only coordinate labels. The zero constructor duplicates the old rows
-- with both signs of the dummy coordinate before splitting it.
inductive FacetEvaluation : List ℝ → List ℝ → Prop where
  | base (a b c : ℝ) : FacetEvaluation [a,b,c] [-a+b+c,a-b+c,a+b-c]
  | ordinary (z r : List ℝ) (p q : ℝ) : FacetEvaluation ((p-q)::z) r →
      FacetEvaluation (p::q::z) ((p+q-z.sum)::r)
  | zero (z r : List ℝ) (p q : ℝ) : FacetEvaluation z r →
      FacetEvaluation (p::q::z)
        ((p+q-z.sum)::(r.map (fun a => a+(p-q)) ++ r.map (fun a => a-(p-q))))
  | relabel (x y r : List ℝ) : x.Perm y → FacetEvaluation x r → FacetEvaluation y r

theorem evaluation_nonempty {x r : List ℝ} (h : FacetEvaluation x r) : r ≠ [] := by
  induction h with
  | base => simp
  | ordinary => simp
  | zero => simp
  | relabel x y r hp h ih => exact ih

theorem all_zero_cons {a : ℝ} {r : List ℝ} (h : AllZero (a::r)) :
    a=0 ∧ AllZero r :=
  ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩

theorem zero_rows_pair {r : List ℝ} {b : ℝ}
    (h : AllZero (r.map (fun a => a+b) ++ r.map (fun a => a-b))) :
    ∀ a ∈ r, a+b=0 ∧ a-b=0 := by
  intro a ha
  exact ⟨h (a+b) (by simp [ha]), h (a-b) (by simp [ha])⟩

-- Full rank in the exact form needed by the zero-split induction.
theorem evaluation_zero_kernel {x r : List ℝ} (h : FacetEvaluation x r)
    (hr : AllZero r) : AllZero x := by
  induction h with
  | base a b c =>
    have h1 := hr (-a+b+c) (by simp)
    have h2 := hr (a-b+c) (by simp)
    have h3 := hr (a+b-c) (by simp)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> linarith
  | ordinary z r p q h ih =>
    obtain ⟨he, hr⟩ := all_zero_cons hr
    have ho := ih hr
    have hb := ho (p-q) (by simp)
    have hz : AllZero z := fun a ha => ho a (by simp [ha])
    have ht := sum_of_all_zero z hz
    intro a ha
    rcases List.mem_cons.mp ha with heq | ha
    · rw [heq]; linarith
    · rcases List.mem_cons.mp ha with heq | ha
      · rw [heq]; linarith
      · exact hz a ha
  | zero z r p q h ih =>
    obtain ⟨he, hr⟩ := all_zero_cons hr
    have hpair := zero_rows_pair hr
    have hne := evaluation_nonempty h
    have hb : p-q=0 := by
      cases r with
      | nil => exact False.elim (hne rfl)
      | cons a r =>
        obtain ⟨h1,h2⟩ := hpair a (by simp)
        linarith
    have hz : AllZero z := ih (fun a ha => by linarith [(hpair a ha).1, (hpair a ha).2])
    have ht := sum_of_all_zero z hz
    intro a ha
    rcases List.mem_cons.mp ha with heq | ha
    · rw [heq]; linarith
    · rcases List.mem_cons.mp ha with heq | ha
      · rw [heq]; linarith
      · exact hz a ha
  | relabel x y r hp h ih =>
    intro a ha; exact ih hr a (hp.mem_iff.mpr ha)

theorem dummy_scalar (a b : ℝ) (h1 : IsSign (a+b)) (h2 : IsSign (a-b)) :
    (b=0 ∧ IsSign a) ∨ (a=0 ∧ IsSign b) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr ⟨by linarith, Or.inr (by linarith)⟩
  · exact Or.inl ⟨by linarith, Or.inr (by linarith)⟩

theorem dummy_rows (r : List ℝ) (b : ℝ) (hne : r ≠ [])
    (h : ∀ a ∈ r, IsSign (a+b) ∧ IsSign (a-b)) :
    (b=0 ∧ AllSign r) ∨ (IsSign b ∧ AllZero r) := by
  by_cases hb : b=0
  · left; refine ⟨hb, ?_⟩
    intro a ha; simpa [hb] using (h a ha).1
  · have hzero : AllZero r := by
      intro a ha
      rcases dummy_scalar a b (h a ha).1 (h a ha).2 with h0 | h0
      · exact False.elim (hb h0.1)
      · exact h0.1
    right; refine ⟨?_, hzero⟩
    cases r with
    | nil => exact False.elim (hne rfl)
    | cons a r => simpa [hzero a (by simp)] using (h a (by simp)).1

-- The full signed-evaluation induction on the explicitly recursive model.
theorem signed_evaluation_rigidity {x r : List ℝ} (h : FacetEvaluation x r)
    (hr : AllSign r) : Good x := by
  induction h with
  | base a b c =>
    exact base_good a b c (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))
  | ordinary z r p q h ih =>
    exact ordinary_good p q z (ih (fun a ha => hr a (by simp [ha]))) (hr _ (by simp))
  | zero z r p q h ih =>
    have he := hr (p+q-z.sum) (by simp)
    have hpair : ∀ a ∈ r, IsSign (a+(p-q)) ∧ IsSign (a-(p-q)) := by
      intro a ha
      exact ⟨hr _ (by simp [ha]), hr _ (by simp [ha])⟩
    rcases dummy_rows r (p-q) (evaluation_nonempty h) hpair with h0 | h0
    · exact zero_good p q z h0.1 (ih h0.2) he
    · exact zero_from_zero p q z (evaluation_zero_kernel h h0.2) h0.1 he
  | relabel x y r hp h ih => exact good_perm hp (ih hr)

-- The useful consequence of the rigidity statement for a signed difference.
theorem good_weak_bound {x : List ℝ} (h : Good x) :
    ∃ s : ℝ, IsSign s ∧ 1 ≤ s*x.sum ∧ ∀ a ∈ x, s*a ≤ s*x.sum := by
  obtain ⟨s, hs, hu | hh⟩ := h
  · refine ⟨s, hs, by linarith [hu.1], ?_⟩
    intro a ha
    rcases hu.2 a ha with h | h <;> linarith [hu.1]
  · refine ⟨s, hs, by linarith [hh.1], ?_⟩
    intro a ha; linarith [hh.1, hh.2 a ha]

def UpperAt (s : ℝ) (x : List ℝ) : Prop :=
  0 < s*x.sum ∧ ∀ a ∈ x, 2*s*a ≤ s*x.sum

def SignedUpper (x : List ℝ) : Prop := ∃ s : ℝ, IsSign s ∧ UpperAt s x

theorem upper_pair (s p q : ℝ) (z : List ℝ) (hs : IsSign s)
    (ht : 0 < s*p+s*q+s*z.sum)
    (hp : 2*s*p ≤ s*p+s*q+s*z.sum)
    (hq : 2*s*q ≤ s*p+s*q+s*z.sum)
    (hz : ∀ a ∈ z, 2*s*a ≤ s*p+s*q+s*z.sum) : SignedUpper (p::q::z) := by
  refine ⟨s, hs, ⟨?_, ?_⟩⟩
  · simp only [List.sum_cons, mul_add]; linarith
  · intro a ha
    simp only [List.sum_cons, mul_add]
    rcases List.mem_cons.mp ha with he | ha
    · rw [he]; linarith
    · rcases List.mem_cons.mp ha with he | ha
      · rw [he]; linarith
      · linarith [hz a ha]

noncomputable def birth (x : List ℝ) (eps : ℝ) : List ℝ :=
  ((x.sum+eps)/2)::((x.sum-eps)/2)::x

-- Both later paired atoms are covered by eps = ±1. No nonnegativity of
-- the original difference x is assumed.
theorem birth_certificate (x : List ℝ) (eps : ℝ) (hx : Good x)
    (he : IsSign eps) : SignedUpper (birth x eps) := by
  obtain ⟨s, hs, ht, hb⟩ := good_weak_bound hx
  have he' := sign_mul hs he
  unfold birth
  have hp : s*((x.sum+eps)/2) = (s*x.sum+s*eps)/2 := by ring
  have hq : s*((x.sum-eps)/2) = (s*x.sum-s*eps)/2 := by ring
  have hp2 : 2*s*((x.sum+eps)/2)=s*x.sum+s*eps := by ring
  have hq2 : 2*s*((x.sum-eps)/2)=s*x.sum-s*eps := by ring
  rcases he' with he' | he' <;> apply upper_pair s _ _ x hs <;>
    try linarith [hp,hq,hp2,hq2]
  all_goals intro a ha; linarith [hb a ha, hp,hq]

-- Arbitrary later zero-slack lifts, including changes of coordinate labels.
noncomputable def ordinaryLift (b : ℝ) (z : List ℝ) : List ℝ :=
  (((b::z).sum)/2)::(((b::z).sum)/2-b)::z

noncomputable def zeroLift (x : List ℝ) : List ℝ := (x.sum/2)::(x.sum/2)::x

theorem upper_ordinary (b : ℝ) (z : List ℝ) (h : SignedUpper (b::z)) :
    SignedUpper (ordinaryLift b z) := by
  obtain ⟨s, hs, ht, hb⟩ := h
  simp only [List.sum_cons, mul_add] at ht hb
  have hhead := hb b (by simp)
  have hz : ∀ a ∈ z, 2*s*a ≤ s*b+s*z.sum := fun a ha => hb a (by simp [ha])
  unfold ordinaryLift
  simp only [List.sum_cons]
  have hp : s*((b+z.sum)/2)=(s*b+s*z.sum)/2 := by ring
  have hq : s*((b+z.sum)/2-b)=(s*z.sum-s*b)/2 := by ring
  have hp2 : 2*s*((b+z.sum)/2)=s*b+s*z.sum := by ring
  have hq2 : 2*s*((b+z.sum)/2-b)=s*z.sum-s*b := by ring
  apply upper_pair s _ _ z hs <;> try linarith [hp,hq,hp2,hq2]
  intro a ha; linarith [hz a ha,hp,hq]

theorem upper_zero (x : List ℝ) (h : SignedUpper x) : SignedUpper (zeroLift x) := by
  obtain ⟨s, hs, ht, hb⟩ := h
  unfold zeroLift
  have hp : s*(x.sum/2)=s*x.sum/2 := by ring
  have hp2 : 2*s*(x.sum/2)=s*x.sum := by ring
  apply upper_pair s _ _ x hs <;> try linarith [hp,hp2]
  intro a ha; linarith [hb a ha,hp]

theorem upper_perm {x y : List ℝ} (hp : x.Perm y) (h : SignedUpper x) : SignedUpper y := by
  obtain ⟨s, hs, ht, hb⟩ := h
  refine ⟨s, hs, ⟨?_, ?_⟩⟩
  · rw [← hp.sum_eq]; exact ht
  · intro a ha; rw [← hp.sum_eq]; exact hb a (hp.mem_iff.mpr ha)

inductive LiftHistory : List ℝ → List ℝ → Prop where
  | refl (x : List ℝ) : LiftHistory x x
  | ordinary (x : List ℝ) (b : ℝ) (z : List ℝ) :
      LiftHistory x (b::z) → LiftHistory x (ordinaryLift b z)
  | zero (x y : List ℝ) : LiftHistory x y → LiftHistory x (zeroLift y)
  | relabel (x y z : List ℝ) : LiftHistory x y → y.Perm z → LiftHistory x z

theorem upper_persistence {x y : List ℝ} (h : LiftHistory x y) (hx : SignedUpper x) :
    SignedUpper y := by
  induction h with
  | refl => exact hx
  | ordinary b z h ih => exact upper_ordinary b z ih
  | zero y h ih => exact upper_zero y ih
  | relabel y z h hp ih => exact upper_perm hp ih

def dot : List ℝ → List ℝ → ℝ
  | b::bs, x::xs => b*x + dot bs xs
  | _, _ => 0

def grading (alpha : ℝ) (beta x : List ℝ) : ℝ := alpha*x.sum-dot beta x

theorem weighted_bound (s T : ℝ) (bs xs : List ℝ)
    (hl : bs.length=xs.length) (hb : ∀ b ∈ bs, 0 ≤ b)
    (hx : ∀ a ∈ xs, 2*s*a ≤ T) : 2*s*dot bs xs ≤ bs.sum*T := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [dot]
  | cons b bs ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      have hh := ih xs (by simpa using hl)
        (fun b hb' => hb b (by simp [hb'])) (fun a ha => hx a (by simp [ha]))
      have hprod := mul_le_mul_of_nonneg_left (hx a (by simp)) (hb b (by simp))
      calc
        2*s*dot (b::bs) (a::xs) = b*(2*s*a)+2*s*dot bs xs := by simp [dot]; ring
        _ ≤ b*T+bs.sum*T := add_le_add hprod hh
        _ = (b::bs).sum*T := by simp; ring

theorem upper_degree_ne_zero (alpha : ℝ) (beta x : List ℝ)
    (hl : beta.length=x.length) (hb : ∀ b ∈ beta, 0 ≤ b)
    (ha : beta.sum<2*alpha) (hx : SignedUpper x) : grading alpha beta x ≠ 0 := by
  obtain ⟨s, hs, ht, hbound⟩ := hx
  have h := weighted_bound s (s*x.sum) beta x hl hb hbound
  have hp : 0 < (2*alpha-beta.sum)*(s*x.sum) := mul_pos (by linarith) ht
  have he : 2*s*grading alpha beta x = 2*alpha*(s*x.sum)-2*s*dot beta x := by
    unfold grading; ring
  intro hz
  rw [hz] at he
  nlinarith

-- The later-pair comparison: genuine row evaluations, explicit birth
-- difference, arbitrary later linear lifts, and an arbitrary admissible grade.
theorem later_pair_noncancellation (x r y : List ℝ) (eps alpha : ℝ) (beta : List ℝ)
    (heval : FacetEvaluation x r) (hr : AllSign r) (heps : IsSign eps)
    (hlift : LiftHistory (birth x eps) y) (hlen : beta.length=y.length)
    (hb : ∀ b ∈ beta, 0 ≤ b) (ha : beta.sum<2*alpha) : grading alpha beta y ≠ 0 := by
  exact upper_degree_ne_zero alpha beta y hlen hb ha
    (upper_persistence hlift (birth_certificate x eps (signed_evaluation_rigidity heval hr) heps))


-- A unit branch really has exactly one nonzero entry, not just a total bound.
theorem unit_decomposition (s : ℝ) (xs : List ℝ) (hs : IsSign s)
    (hu : UnitAt s xs) :
    ∃ l r : List ℝ, xs = l ++ (s::r) ∧ AllZero l ∧ AllZero r := by
  induction xs with
  | nil =>
    have ht := hu.1
    simp at ht
  | cons a xs ih =>
    have ht := hu.1
    simp only [List.sum_cons, mul_add] at ht
    have hb := hu.2 a (by simp)
    have hz : ∀ b ∈ xs, s*b=0 ∨ s*b=1 := fun b hb' => hu.2 b (by simp [hb'])
    rcases hb with hb | hb
    · have ha : a=0 := by
        rcases hs with hs' | hs' <;> rw [hs'] at hb <;> linarith
      obtain ⟨l,r,heq,hl,hr⟩ := ih ⟨by linarith, hz⟩
      refine ⟨a::l,r,?_,?_,hr⟩
      · rw [List.cons_append, heq]
      · intro b hb'
        rcases List.mem_cons.mp hb' with he | he
        · rw [he]; exact ha
        · exact hl b he
    · have ha : a=s := by
        rcases hs with hs' | hs' <;> rw [hs'] at hb ⊢ <;> linarith
      have htail := unit_tail_zero s xs hz (by linarith)
      refine ⟨[],xs,by simp [ha],by simp [AllZero],?_⟩
      intro b hb'
      have h := htail b hb'
      rcases hs with hs' | hs' <;> rw [hs'] at h <;> linarith

theorem signed_evaluation_exact {x r : List ℝ} (h : FacetEvaluation x r)
    (hr : AllSign r) :
    ∃ s : ℝ, IsSign s ∧
      ((∃ l t : List ℝ, x = l ++ (s::t) ∧ AllZero l ∧ AllZero t) ∨ HighAt s x) := by
  obtain ⟨s,hs,hu | hh⟩ := signed_evaluation_rigidity h hr
  · exact ⟨s,hs,Or.inl (unit_decomposition s x hs hu)⟩
  · exact ⟨s,hs,Or.inr hh⟩

-- Relation row evaluations: c has slack 1 and R has slack 0 or 2.
theorem relation_row_sign (a b : ℝ) (ha : a=1) (hb : b=0 ∨ b=2) :
    IsSign (a-b) := by
  rcases hb with hb | hb <;> rw [ha,hb] <;> norm_num [IsSign]

def difference : List ℝ → List ℝ → List ℝ
  | a::atail, b::btail => (a-b)::difference atail btail
  | _, _ => []

theorem sum_difference (p r : List ℝ) (hl : p.length=r.length) :
    (difference p r).sum = p.sum-r.sum := by
  induction p generalizing r with
  | nil => cases r <;> simp_all [difference]
  | cons a p ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      have ht := ih r (by simpa using hl)
      simp only [difference,List.sum_cons,ht]
      ring

theorem dot_difference (beta p r : List ℝ)
    (hl : p.length=r.length) :
    dot beta (difference p r)=dot beta p-dot beta r := by
  induction beta generalizing p r with
  | nil => simp [dot]
  | cons b beta ih =>
    cases p with
    | nil => cases r <;> simp_all [dot,difference]
    | cons a p =>
      cases r with
      | nil => simp at hl
      | cons c r =>
        have ht := ih p r (by simpa using hl)
        simp only [difference,dot,ht]
        ring

theorem later_pair_degrees_ne (x rows p r : List ℝ) (eps alpha : ℝ) (beta : List ℝ)
    (heval : FacetEvaluation x rows) (hr : AllSign rows) (heps : IsSign eps)
    (hlift : LiftHistory (birth x eps) (difference p r))
    (hlen : beta.length=(difference p r).length) (hpr : p.length=r.length)
    (hb : ∀ b ∈ beta, 0 ≤ b) (ha : beta.sum<2*alpha) :
    grading alpha beta p ≠ grading alpha beta r := by
  have h := later_pair_noncancellation x rows (difference p r) eps alpha beta
    heval hr heps hlift hlen hb ha
  have he : grading alpha beta (difference p r) = grading alpha beta p-grading alpha beta r := by
    unfold grading
    rw [sum_difference p r hpr, dot_difference beta p r hpr]
    ring
  intro heq
  apply h
  rw [he,heq,sub_self]

-- Concrete, nonempty model and sign-evaluation regressions.
theorem base_example : FacetEvaluation [1,0,0] [-1,1,1] := by
  convert FacetEvaluation.base 1 0 0 using 1 <;> norm_num

theorem example_good : Good [1,0,0] := by
  apply signed_evaluation_rigidity base_example
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [IsSign]

end ThresholdSignedV4

#print axioms ThresholdSignedV4.sign_neg
#print axioms ThresholdSignedV4.sign_mul
#print axioms ThresholdSignedV4.sum_nonneg_scaled
#print axioms ThresholdSignedV4.member_le_sum_scaled
#print axioms ThresholdSignedV4.sum_of_all_zero
#print axioms ThresholdSignedV4.unit_tail_zero
#print axioms ThresholdSignedV4.unit_pair
#print axioms ThresholdSignedV4.high_pair
#print axioms ThresholdSignedV4.base_good
#print axioms ThresholdSignedV4.ordinary_good
#print axioms ThresholdSignedV4.zero_good
#print axioms ThresholdSignedV4.zero_from_zero
#print axioms ThresholdSignedV4.good_perm
#print axioms ThresholdSignedV4.evaluation_nonempty
#print axioms ThresholdSignedV4.all_zero_cons
#print axioms ThresholdSignedV4.zero_rows_pair
#print axioms ThresholdSignedV4.evaluation_zero_kernel
#print axioms ThresholdSignedV4.dummy_scalar
#print axioms ThresholdSignedV4.dummy_rows
#print axioms ThresholdSignedV4.signed_evaluation_rigidity
#print axioms ThresholdSignedV4.good_weak_bound
#print axioms ThresholdSignedV4.upper_pair
#print axioms ThresholdSignedV4.birth_certificate
#print axioms ThresholdSignedV4.upper_ordinary
#print axioms ThresholdSignedV4.upper_zero
#print axioms ThresholdSignedV4.upper_perm
#print axioms ThresholdSignedV4.upper_persistence
#print axioms ThresholdSignedV4.weighted_bound
#print axioms ThresholdSignedV4.upper_degree_ne_zero
#print axioms ThresholdSignedV4.later_pair_noncancellation
#print axioms ThresholdSignedV4.unit_decomposition
#print axioms ThresholdSignedV4.signed_evaluation_exact
#print axioms ThresholdSignedV4.relation_row_sign
#print axioms ThresholdSignedV4.sum_difference
#print axioms ThresholdSignedV4.dot_difference
#print axioms ThresholdSignedV4.later_pair_degrees_ne
#print axioms ThresholdSignedV4.base_example
#print axioms ThresholdSignedV4.example_good
