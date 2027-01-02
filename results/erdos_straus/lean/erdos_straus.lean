import Mathlib

/-! AXIOM swarm export for `erdos_straus`.
    Statement: forall n >= 2: exists x >= 1: exists y >= 1: exists z >= 1: 4/n = 1/x + 1/y + 1/z
    Class lemmas only (denominator-cleared form). The reduction step is not
    formalized in Lean yet. -/

set_option maxHeartbeats 400000

/-- class n = 12k + 5, k = m + 0. Witnesses: ['12*k + 5', '4*k + 2', '48*k**2 + 44*k + 10'] -/
theorem cls_12_5 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12*(m:ℤ) + 5)*x*y - (12*(m:ℤ) + 5)*x*z - (12*(m:ℤ) + 5)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(12*(m:ℤ) + 5), (4*(m:ℤ) + 2), (48*(m:ℤ)^2 + 44*(m:ℤ) + 10), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 709, k = m + 0. Witnesses: ['88200*k**2 + 149205*k + 63101', '210*k + 178', '176400*k**2 + 298410*k + 126202'] -/
theorem cls_840_709 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 709)*x*y - (840*(m:ℤ) + 709)*x*z - (840*(m:ℤ) + 709)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(88200*(m:ℤ)^2 + 149205*(m:ℤ) + 63101), (210*(m:ℤ) + 178), (176400*(m:ℤ)^2 + 298410*(m:ℤ) + 126202), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 60k + 13, k = m + 0. Witnesses: ['2700*k**2 + 1185*k + 130', '90*k + 20', '18*k + 4'] -/
theorem cls_60_13 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(60*(m:ℤ) + 13)*x*y - (60*(m:ℤ) + 13)*x*z - (60*(m:ℤ) + 13)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2700*(m:ℤ)^2 + 1185*(m:ℤ) + 130), (90*(m:ℤ) + 20), (18*(m:ℤ) + 4), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 4k + 3, k = m + 0. Witnesses: ['2*k + 2', '2*k + 2', '4*k**2 + 7*k + 3'] -/
theorem cls_4_3 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(4*(m:ℤ) + 3)*x*y - (4*(m:ℤ) + 3)*x*z - (4*(m:ℤ) + 3)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2*(m:ℤ) + 2), (2*(m:ℤ) + 2), (4*(m:ℤ)^2 + 7*(m:ℤ) + 3), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 613, k = m + 0. Witnesses: ['210*k + 154', '176400*k**2 + 258090*k + 94402', '88200*k**2 + 129045*k + 47201'] -/
theorem cls_840_613 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 613)*x*y - (840*(m:ℤ) + 613)*x*z - (840*(m:ℤ) + 613)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 154), (176400*(m:ℤ)^2 + 258090*(m:ℤ) + 94402), (88200*(m:ℤ)^2 + 129045*(m:ℤ) + 47201), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 253, k = m + 0. Witnesses: ['105*k + 65', '6300*k**2 + 7695*k + 2350', '55566000*k**4 + 135739800*k**3 + 124345935*k**2 + 50625405*k + 7729150'] -/
theorem cls_420_253 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 253)*x*y - (420*(m:ℤ) + 253)*x*z - (420*(m:ℤ) + 253)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(105*(m:ℤ) + 65), (6300*(m:ℤ)^2 + 7695*(m:ℤ) + 2350), (55566000*(m:ℤ)^4 + 135739800*(m:ℤ)^3 + 124345935*(m:ℤ)^2 + 50625405*(m:ℤ) + 7729150), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 60k + 37, k = m + 0. Witnesses: ['15*k + 10', '300*k**2 + 385*k + 125', '54000*k**4 + 138600*k**3 + 133635*k**2 + 57365*k + 9250'] -/
theorem cls_60_37 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(60*(m:ℤ) + 37)*x*y - (60*(m:ℤ) + 37)*x*z - (60*(m:ℤ) + 37)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15*(m:ℤ) + 10), (300*(m:ℤ)^2 + 385*(m:ℤ) + 125), (54000*(m:ℤ)^4 + 138600*(m:ℤ)^3 + 133635*(m:ℤ)^2 + 57365*(m:ℤ) + 9250), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 13, k = m + 0. Witnesses: ['105*k + 5', '6300*k**2 + 495*k + 10', '55566000*k**4 + 8731800*k**3 + 513135*k**2 + 13365*k + 130'] -/
theorem cls_420_13 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 13)*x*y - (420*(m:ℤ) + 13)*x*z - (420*(m:ℤ) + 13)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(105*(m:ℤ) + 5), (6300*(m:ℤ)^2 + 495*(m:ℤ) + 10), (55566000*(m:ℤ)^4 + 8731800*(m:ℤ)^3 + 513135*(m:ℤ)^2 + 13365*(m:ℤ) + 130), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 541, k = m + 0. Witnesses: ['210*k + 136', '176400*k**2 + 227850*k + 73576', '88200*k**2 + 113925*k + 36788'] -/
theorem cls_840_541 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 541)*x*y - (840*(m:ℤ) + 541)*x*z - (840*(m:ℤ) + 541)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 136), (176400*(m:ℤ)^2 + 227850*(m:ℤ) + 73576), (88200*(m:ℤ)^2 + 113925*(m:ℤ) + 36788), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 229, k = m + 0. Witnesses: ['210*k + 58', '176400*k**2 + 96810*k + 13282', '88200*k**2 + 48405*k + 6641'] -/
theorem cls_840_229 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 229)*x*y - (840*(m:ℤ) + 229)*x*z - (840*(m:ℤ) + 229)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 58), (176400*(m:ℤ)^2 + 96810*(m:ℤ) + 13282), (88200*(m:ℤ)^2 + 48405*(m:ℤ) + 6641), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 4k + 2, k = m + 0. Witnesses: ['4*k + 2', '4*k + 2', '2*k + 1'] -/
theorem cls_4_2 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(4*(m:ℤ) + 2)*x*y - (4*(m:ℤ) + 2)*x*z - (4*(m:ℤ) + 2)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4*(m:ℤ) + 2), (4*(m:ℤ) + 2), (2*(m:ℤ) + 1), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 13, k = m + 0. Witnesses: ['210*k + 4', '176400*k**2 + 6090*k + 52', '88200*k**2 + 3045*k + 26'] -/
theorem cls_840_13 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 13)*x*y - (840*(m:ℤ) + 13)*x*z - (840*(m:ℤ) + 13)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 4), (176400*(m:ℤ)^2 + 6090*(m:ℤ) + 52), (88200*(m:ℤ)^2 + 3045*(m:ℤ) + 26), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 37, k = m + 0. Witnesses: ['210*k + 10', '176400*k**2 + 16170*k + 370', '88200*k**2 + 8085*k + 185'] -/
theorem cls_840_37 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 37)*x*y - (840*(m:ℤ) + 37)*x*z - (840*(m:ℤ) + 37)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 10), (176400*(m:ℤ)^2 + 16170*(m:ℤ) + 370), (88200*(m:ℤ)^2 + 8085*(m:ℤ) + 185), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 61, k = m + 0. Witnesses: ['210*k + 16', '176400*k**2 + 26250*k + 976', '88200*k**2 + 13125*k + 488'] -/
theorem cls_840_61 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 61)*x*y - (840*(m:ℤ) + 61)*x*z - (840*(m:ℤ) + 61)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 16), (176400*(m:ℤ)^2 + 26250*(m:ℤ) + 976), (88200*(m:ℤ)^2 + 13125*(m:ℤ) + 488), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 109, k = m + 0. Witnesses: ['210*k + 28', '176400*k**2 + 46410*k + 3052', '88200*k**2 + 23205*k + 1526'] -/
theorem cls_840_109 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 109)*x*y - (840*(m:ℤ) + 109)*x*z - (840*(m:ℤ) + 109)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 28), (176400*(m:ℤ)^2 + 46410*(m:ℤ) + 3052), (88200*(m:ℤ)^2 + 23205*(m:ℤ) + 1526), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 157, k = m + 0. Witnesses: ['210*k + 40', '176400*k**2 + 66570*k + 6280', '88200*k**2 + 33285*k + 3140'] -/
theorem cls_840_157 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 157)*x*y - (840*(m:ℤ) + 157)*x*z - (840*(m:ℤ) + 157)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 40), (176400*(m:ℤ)^2 + 66570*(m:ℤ) + 6280), (88200*(m:ℤ)^2 + 33285*(m:ℤ) + 3140), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 181, k = m + 0. Witnesses: ['210*k + 46', '176400*k**2 + 76650*k + 8326', '88200*k**2 + 38325*k + 4163'] -/
theorem cls_840_181 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 181)*x*y - (840*(m:ℤ) + 181)*x*z - (840*(m:ℤ) + 181)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 46), (176400*(m:ℤ)^2 + 76650*(m:ℤ) + 8326), (88200*(m:ℤ)^2 + 38325*(m:ℤ) + 4163), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 253, k = m + 0. Witnesses: ['210*k + 64', '176400*k**2 + 106890*k + 16192', '88200*k**2 + 53445*k + 8096'] -/
theorem cls_840_253 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 253)*x*y - (840*(m:ℤ) + 253)*x*z - (840*(m:ℤ) + 253)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 64), (176400*(m:ℤ)^2 + 106890*(m:ℤ) + 16192), (88200*(m:ℤ)^2 + 53445*(m:ℤ) + 8096), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 277, k = m + 0. Witnesses: ['210*k + 70', '176400*k**2 + 116970*k + 19390', '88200*k**2 + 58485*k + 9695'] -/
theorem cls_840_277 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 277)*x*y - (840*(m:ℤ) + 277)*x*z - (840*(m:ℤ) + 277)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 70), (176400*(m:ℤ)^2 + 116970*(m:ℤ) + 19390), (88200*(m:ℤ)^2 + 58485*(m:ℤ) + 9695), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 349, k = m + 0. Witnesses: ['210*k + 88', '176400*k**2 + 147210*k + 30712', '88200*k**2 + 73605*k + 15356'] -/
theorem cls_840_349 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 349)*x*y - (840*(m:ℤ) + 349)*x*z - (840*(m:ℤ) + 349)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 88), (176400*(m:ℤ)^2 + 147210*(m:ℤ) + 30712), (88200*(m:ℤ)^2 + 73605*(m:ℤ) + 15356), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 373, k = m + 0. Witnesses: ['210*k + 94', '176400*k**2 + 157290*k + 35062', '88200*k**2 + 78645*k + 17531'] -/
theorem cls_840_373 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 373)*x*y - (840*(m:ℤ) + 373)*x*z - (840*(m:ℤ) + 373)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 94), (176400*(m:ℤ)^2 + 157290*(m:ℤ) + 35062), (88200*(m:ℤ)^2 + 78645*(m:ℤ) + 17531), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 397, k = m + 0. Witnesses: ['210*k + 100', '176400*k**2 + 167370*k + 39700', '88200*k**2 + 83685*k + 19850'] -/
theorem cls_840_397 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 397)*x*y - (840*(m:ℤ) + 397)*x*z - (840*(m:ℤ) + 397)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 100), (176400*(m:ℤ)^2 + 167370*(m:ℤ) + 39700), (88200*(m:ℤ)^2 + 83685*(m:ℤ) + 19850), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 421, k = m + 0. Witnesses: ['210*k + 106', '176400*k**2 + 177450*k + 44626', '88200*k**2 + 88725*k + 22313'] -/
theorem cls_840_421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 421)*x*y - (840*(m:ℤ) + 421)*x*z - (840*(m:ℤ) + 421)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 106), (176400*(m:ℤ)^2 + 177450*(m:ℤ) + 44626), (88200*(m:ℤ)^2 + 88725*(m:ℤ) + 22313), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 493, k = m + 0. Witnesses: ['210*k + 124', '176400*k**2 + 207690*k + 61132', '88200*k**2 + 103845*k + 30566'] -/
theorem cls_840_493 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 493)*x*y - (840*(m:ℤ) + 493)*x*z - (840*(m:ℤ) + 493)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 124), (176400*(m:ℤ)^2 + 207690*(m:ℤ) + 61132), (88200*(m:ℤ)^2 + 103845*(m:ℤ) + 30566), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 517, k = m + 0. Witnesses: ['210*k + 130', '176400*k**2 + 217770*k + 67210', '88200*k**2 + 108885*k + 33605'] -/
theorem cls_840_517 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 517)*x*y - (840*(m:ℤ) + 517)*x*z - (840*(m:ℤ) + 517)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 130), (176400*(m:ℤ)^2 + 217770*(m:ℤ) + 67210), (88200*(m:ℤ)^2 + 108885*(m:ℤ) + 33605), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 589, k = m + 0. Witnesses: ['210*k + 148', '176400*k**2 + 248010*k + 87172', '88200*k**2 + 124005*k + 43586'] -/
theorem cls_840_589 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 589)*x*y - (840*(m:ℤ) + 589)*x*z - (840*(m:ℤ) + 589)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 148), (176400*(m:ℤ)^2 + 248010*(m:ℤ) + 87172), (88200*(m:ℤ)^2 + 124005*(m:ℤ) + 43586), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 661, k = m + 0. Witnesses: ['210*k + 166', '176400*k**2 + 278250*k + 109726', '88200*k**2 + 139125*k + 54863'] -/
theorem cls_840_661 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 661)*x*y - (840*(m:ℤ) + 661)*x*z - (840*(m:ℤ) + 661)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 166), (176400*(m:ℤ)^2 + 278250*(m:ℤ) + 109726), (88200*(m:ℤ)^2 + 139125*(m:ℤ) + 54863), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 697, k = m + 0. Witnesses: ['210*k + 175', '58800*k**2 + 97790*k + 40660', '2074464000*k**4 + 6900062400*k**3 + 8606641260*k**2 + 4771271890*k + 991900700'] -/
theorem cls_840_697 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 697)*x*y - (840*(m:ℤ) + 697)*x*z - (840*(m:ℤ) + 697)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 175), (58800*(m:ℤ)^2 + 97790*(m:ℤ) + 40660), (2074464000*(m:ℤ)^4 + 6900062400*(m:ℤ)^3 + 8606641260*(m:ℤ)^2 + 4771271890*(m:ℤ) + 991900700), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 733, k = m + 0. Witnesses: ['210*k + 184', '176400*k**2 + 308490*k + 134872', '88200*k**2 + 154245*k + 67436'] -/
theorem cls_840_733 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 733)*x*y - (840*(m:ℤ) + 733)*x*z - (840*(m:ℤ) + 733)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 184), (176400*(m:ℤ)^2 + 308490*(m:ℤ) + 134872), (88200*(m:ℤ)^2 + 154245*(m:ℤ) + 67436), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 757, k = m + 0. Witnesses: ['210*k + 190', '176400*k**2 + 318570*k + 143830', '88200*k**2 + 159285*k + 71915'] -/
theorem cls_840_757 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 757)*x*y - (840*(m:ℤ) + 757)*x*z - (840*(m:ℤ) + 757)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 190), (176400*(m:ℤ)^2 + 318570*(m:ℤ) + 143830), (88200*(m:ℤ)^2 + 159285*(m:ℤ) + 71915), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 781, k = m + 0. Witnesses: ['210*k + 196', '176400*k**2 + 328650*k + 153076', '88200*k**2 + 164325*k + 76538'] -/
theorem cls_840_781 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 781)*x*y - (840*(m:ℤ) + 781)*x*z - (840*(m:ℤ) + 781)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 196), (176400*(m:ℤ)^2 + 328650*(m:ℤ) + 153076), (88200*(m:ℤ)^2 + 164325*(m:ℤ) + 76538), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 829, k = m + 0. Witnesses: ['210*k + 208', '176400*k**2 + 348810*k + 172432', '88200*k**2 + 174405*k + 86216'] -/
theorem cls_840_829 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 829)*x*y - (840*(m:ℤ) + 829)*x*z - (840*(m:ℤ) + 829)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 208), (176400*(m:ℤ)^2 + 348810*(m:ℤ) + 172432), (88200*(m:ℤ)^2 + 174405*(m:ℤ) + 86216), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 181, k = m + 0. Witnesses: ['840*k + 362', '50400*k**2 + 43560*k + 9412', '120*k + 52'] -/
theorem cls_420_181 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 181)*x*y - (420*(m:ℤ) + 181)*x*z - (420*(m:ℤ) + 181)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(840*(m:ℤ) + 362), (50400*(m:ℤ)^2 + 43560*(m:ℤ) + 9412), (120*(m:ℤ) + 52), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 601, k = m + 0. Witnesses: ['210*k + 154', '176400*k**2 + 255570*k + 92554', '12600*k**2 + 18255*k + 6611'] -/
theorem cls_840_601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 601)*x*y - (840*(m:ℤ) + 601)*x*z - (840*(m:ℤ) + 601)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 154), (176400*(m:ℤ)^2 + 255570*(m:ℤ) + 92554), (12600*(m:ℤ)^2 + 18255*(m:ℤ) + 6611), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 769, k = m + 0. Witnesses: ['210*k + 196', '176400*k**2 + 326130*k + 150724', '12600*k**2 + 23295*k + 10766'] -/
theorem cls_840_769 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 769)*x*y - (840*(m:ℤ) + 769)*x*z - (840*(m:ℤ) + 769)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(210*(m:ℤ) + 196), (176400*(m:ℤ)^2 + 326130*(m:ℤ) + 150724), (12600*(m:ℤ)^2 + 23295*(m:ℤ) + 10766), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 481, k = m + 0. Witnesses: ['88200*k**2 + 103425*k + 30303', '210*k + 126', '8400*k**2 + 9850*k + 2886'] -/
theorem cls_840_481 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 481)*x*y - (840*(m:ℤ) + 481)*x*z - (840*(m:ℤ) + 481)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(88200*(m:ℤ)^2 + 103425*(m:ℤ) + 30303), (210*(m:ℤ) + 126), (8400*(m:ℤ)^2 + 9850*(m:ℤ) + 2886), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 649, k = m + 0. Witnesses: ['88200*k**2 + 138705*k + 54516', '210*k + 168', '8400*k**2 + 13210*k + 5192'] -/
theorem cls_840_649 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 649)*x*y - (840*(m:ℤ) + 649)*x*z - (840*(m:ℤ) + 649)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(88200*(m:ℤ)^2 + 138705*(m:ℤ) + 54516), (210*(m:ℤ) + 168), (8400*(m:ℤ)^2 + 13210*(m:ℤ) + 5192), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 241, k = m + 0. Witnesses: ['840*k + 482', '120*k + 69', '100800*k**2 + 115800*k + 33258'] -/
theorem cls_420_241 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 241)*x*y - (420*(m:ℤ) + 241)*x*z - (420*(m:ℤ) + 241)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(840*(m:ℤ) + 482), (120*(m:ℤ) + 69), (100800*(m:ℤ)^2 + 115800*(m:ℤ) + 33258), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 409, k = m + 0. Witnesses: ['840*k + 818', '120*k + 117', '100800*k**2 + 196440*k + 95706'] -/
theorem cls_420_409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 409)*x*y - (420*(m:ℤ) + 409)*x*z - (420*(m:ℤ) + 409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(840*(m:ℤ) + 818), (120*(m:ℤ) + 117), (100800*(m:ℤ)^2 + 196440*(m:ℤ) + 95706), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 1801, k = m + 0. Witnesses: ['6930*k + 451', '64033200*k**2 + 8327550*k + 270754', '1118250191520000*k**4 + 290858004360000*k**3 + 28369730258100*k**2 + 1229837566650*k + 19992746114'] -/
theorem cls_27720_1801 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 1801)*x*y - (27720*(m:ℤ) + 1801)*x*z - (27720*(m:ℤ) + 1801)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 451), (64033200*(m:ℤ)^2 + 8327550*(m:ℤ) + 270754), (1118250191520000*(m:ℤ)^4 + 290858004360000*(m:ℤ)^3 + 28369730258100*(m:ℤ)^2 + 1229837566650*(m:ℤ) + 19992746114), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 4729, k = m + 0. Witnesses: ['6930*k + 1188', '192099600*k**2 + 65703330*k + 5618052', '8731800*k**2 + 2986515*k + 255366'] -/
theorem cls_27720_4729 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 4729)*x*y - (27720*(m:ℤ) + 4729)*x*z - (27720*(m:ℤ) + 4729)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1188), (192099600*(m:ℤ)^2 + 65703330*(m:ℤ) + 5618052), (8731800*(m:ℤ)^2 + 2986515*(m:ℤ) + 255366), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 5881, k = m + 0. Witnesses: ['6930*k + 1474', '12806640*k**2 + 5440974*k + 577907', '223650038304000*k**4 + 190037987092800*k**3 + 60554021566500*k**2 + 8575568090166*k + 455421922978'] -/
theorem cls_27720_5881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 5881)*x*y - (27720*(m:ℤ) + 5881)*x*z - (27720*(m:ℤ) + 5881)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1474), (12806640*(m:ℤ)^2 + 5440974*(m:ℤ) + 577907), (223650038304000*(m:ℤ)^4 + 190037987092800*(m:ℤ)^3 + 60554021566500*(m:ℤ)^2 + 8575568090166*(m:ℤ) + 455421922978), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 6841, k = m + 0. Witnesses: ['6930*k + 1716', '192099600*k**2 + 94975650*k + 11739156', '8731800*k**2 + 4317075*k + 533598'] -/
theorem cls_27720_6841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 6841)*x*y - (27720*(m:ℤ) + 6841)*x*z - (27720*(m:ℤ) + 6841)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1716), (192099600*(m:ℤ)^2 + 94975650*(m:ℤ) + 11739156), (8731800*(m:ℤ)^2 + 4317075*(m:ℤ) + 533598), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 7081, k = m + 0. Witnesses: ['6930*k + 1771', '64033200*k**2 + 32721150*k + 4180154', '1118250191520000*k**4 + 1142858150280000*k**3 + 438002917298100*k**2 + 74606937855450*k + 4765546946314'] -/
theorem cls_27720_7081 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 7081)*x*y - (27720*(m:ℤ) + 7081)*x*z - (27720*(m:ℤ) + 7081)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1771), (64033200*(m:ℤ)^2 + 32721150*(m:ℤ) + 4180154), (1118250191520000*(m:ℤ)^4 + 1142858150280000*(m:ℤ)^3 + 438002917298100*(m:ℤ)^2 + 74606937855450*(m:ℤ) + 4765546946314), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 7729, k = m + 0. Witnesses: ['6930*k + 1936', '12806640*k**2 + 7148526*k + 997557', '223650038304000*k**4 + 249677997307200*k**3 + 104525620006500*k**2 + 19448344172334*k + 1356980777328'] -/
theorem cls_27720_7729 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 7729)*x*y - (27720*(m:ℤ) + 7729)*x*z - (27720*(m:ℤ) + 7729)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1936), (12806640*(m:ℤ)^2 + 7148526*(m:ℤ) + 997557), (223650038304000*(m:ℤ)^4 + 249677997307200*(m:ℤ)^3 + 104525620006500*(m:ℤ)^2 + 19448344172334*(m:ℤ) + 1356980777328), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 8689, k = m + 0. Witnesses: ['6930*k + 2178', '192099600*k**2 + 120588930*k + 18924642', '8731800*k**2 + 5481315*k + 860211'] -/
theorem cls_27720_8689 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 8689)*x*y - (27720*(m:ℤ) + 8689)*x*z - (27720*(m:ℤ) + 8689)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2178), (192099600*(m:ℤ)^2 + 120588930*(m:ℤ) + 18924642), (8731800*(m:ℤ)^2 + 5481315*(m:ℤ) + 860211), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 11041, k = m + 0. Witnesses: ['6930*k + 2761', '64033200*k**2 + 51016350*k + 10161404', '1118250191520000*k**4 + 1781858259720000*k**3 + 1064727862298100*k**2 + 282762354232050*k + 28160207452564'] -/
theorem cls_27720_11041 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 11041)*x*y - (27720*(m:ℤ) + 11041)*x*z - (27720*(m:ℤ) + 11041)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2761), (64033200*(m:ℤ)^2 + 51016350*(m:ℤ) + 10161404), (1118250191520000*(m:ℤ)^4 + 1781858259720000*(m:ℤ)^3 + 1064727862298100*(m:ℤ)^2 + 282762354232050*(m:ℤ) + 28160207452564), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 13969, k = m + 0. Witnesses: ['6930*k + 3498', '192099600*k**2 + 193769730*k + 48863562', '8731800*k**2 + 8807715*k + 2221071'] -/
theorem cls_27720_13969 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 13969)*x*y - (27720*(m:ℤ) + 13969)*x*z - (27720*(m:ℤ) + 13969)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3498), (192099600*(m:ℤ)^2 + 193769730*(m:ℤ) + 48863562), (8731800*(m:ℤ)^2 + 8807715*(m:ℤ) + 2221071), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 15121, k = m + 0. Witnesses: ['6930*k + 3784', '12806640*k**2 + 13978734*k + 3814525', '223650038304000*k**4 + 488238038164800*k**3 + 399692034195300*k**2 + 145424250506766*k + 19841724788600'] -/
theorem cls_27720_15121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 15121)*x*y - (27720*(m:ℤ) + 15121)*x*z - (27720*(m:ℤ) + 15121)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3784), (12806640*(m:ℤ)^2 + 13978734*(m:ℤ) + 3814525), (223650038304000*(m:ℤ)^4 + 488238038164800*(m:ℤ)^3 + 399692034195300*(m:ℤ)^2 + 145424250506766*(m:ℤ) + 19841724788600), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 16081, k = m + 0. Witnesses: ['6930*k + 4026', '192099600*k**2 + 223042050*k + 64742106', '8731800*k**2 + 10138275*k + 2942823'] -/
theorem cls_27720_16081 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 16081)*x*y - (27720*(m:ℤ) + 16081)*x*z - (27720*(m:ℤ) + 16081)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4026), (192099600*(m:ℤ)^2 + 223042050*(m:ℤ) + 64742106), (8731800*(m:ℤ)^2 + 10138275*(m:ℤ) + 2942823), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 16321, k = m + 0. Witnesses: ['6930*k + 4081', '64033200*k**2 + 75409950*k + 22202004', '1118250191520000*k**4 + 2633858405640000*k**3 + 2326361195258100*k**2 + 913228294520850*k + 134435154602364'] -/
theorem cls_27720_16321 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 16321)*x*y - (27720*(m:ℤ) + 16321)*x*z - (27720*(m:ℤ) + 16321)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4081), (64033200*(m:ℤ)^2 + 75409950*(m:ℤ) + 22202004), (1118250191520000*(m:ℤ)^4 + 2633858405640000*(m:ℤ)^3 + 2326361195258100*(m:ℤ)^2 + 913228294520850*(m:ℤ) + 134435154602364), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 16969, k = m + 0. Witnesses: ['6930*k + 4246', '12806640*k**2 + 15686286*k + 4803359', '223650038304000*k**4 + 547878048379200*k**3 + 503303642849700*k**2 + 205491428953734*k + 31462164764206'] -/
theorem cls_27720_16969 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 16969)*x*y - (27720*(m:ℤ) + 16969)*x*z - (27720*(m:ℤ) + 16969)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4246), (12806640*(m:ℤ)^2 + 15686286*(m:ℤ) + 4803359), (223650038304000*(m:ℤ)^4 + 547878048379200*(m:ℤ)^3 + 503303642849700*(m:ℤ)^2 + 205491428953734*(m:ℤ) + 31462164764206), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 17929, k = m + 0. Witnesses: ['6930*k + 4488', '192099600*k**2 + 248655330*k + 80465352', '8731800*k**2 + 11302515*k + 3657516'] -/
theorem cls_27720_17929 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 17929)*x*y - (27720*(m:ℤ) + 17929)*x*z - (27720*(m:ℤ) + 17929)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4488), (192099600*(m:ℤ)^2 + 248655330*(m:ℤ) + 80465352), (8731800*(m:ℤ)^2 + 11302515*(m:ℤ) + 3657516), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 20281, k = m + 0. Witnesses: ['6930*k + 5071', '64033200*k**2 + 93705150*k + 34281654', '1118250191520000*k**4 + 3272858515080000*k**3 + 3592086249698100*k**2 + 1752200377377450*k + 320517729620814'] -/
theorem cls_27720_20281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 20281)*x*y - (27720*(m:ℤ) + 20281)*x*z - (27720*(m:ℤ) + 20281)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5071), (64033200*(m:ℤ)^2 + 93705150*(m:ℤ) + 34281654), (1118250191520000*(m:ℤ)^4 + 3272858515080000*(m:ℤ)^3 + 3592086249698100*(m:ℤ)^2 + 1752200377377450*(m:ℤ) + 320517729620814), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 23209, k = m + 0. Witnesses: ['6930*k + 5808', '192099600*k**2 + 321836130*k + 134797872', '8731800*k**2 + 14628915*k + 6127176'] -/
theorem cls_27720_23209 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 23209)*x*y - (27720*(m:ℤ) + 23209)*x*z - (27720*(m:ℤ) + 23209)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5808), (192099600*(m:ℤ)^2 + 321836130*(m:ℤ) + 134797872), (8731800*(m:ℤ)^2 + 14628915*(m:ℤ) + 6127176), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 24361, k = m + 0. Witnesses: ['6930*k + 6094', '12806640*k**2 + 22516494*k + 9897063', '223650038304000*k**4 + 786438089236800*k**3 + 1037030097896100*k**2 + 607764958366566*k + 133570702865622'] -/
theorem cls_27720_24361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 24361)*x*y - (27720*(m:ℤ) + 24361)*x*z - (27720*(m:ℤ) + 24361)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6094), (12806640*(m:ℤ)^2 + 22516494*(m:ℤ) + 9897063), (223650038304000*(m:ℤ)^4 + 786438089236800*(m:ℤ)^3 + 1037030097896100*(m:ℤ)^2 + 607764958366566*(m:ℤ) + 133570702865622), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 25321, k = m + 0. Witnesses: ['6930*k + 6336', '192099600*k**2 + 351108450*k + 160433856', '8731800*k**2 + 15959475*k + 7292448'] -/
theorem cls_27720_25321 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 25321)*x*y - (27720*(m:ℤ) + 25321)*x*z - (27720*(m:ℤ) + 25321)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6336), (192099600*(m:ℤ)^2 + 351108450*(m:ℤ) + 160433856), (8731800*(m:ℤ)^2 + 15959475*(m:ℤ) + 7292448), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 25561, k = m + 0. Witnesses: ['6930*k + 6391', '64033200*k**2 + 118098750*k + 54453454', '1118250191520000*k**4 + 4124858661000000*k**3 + 5705719728578100*k**2 + 3507755254946250*k + 808685032600214'] -/
theorem cls_27720_25561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 25561)*x*y - (27720*(m:ℤ) + 25561)*x*z - (27720*(m:ℤ) + 25561)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6391), (64033200*(m:ℤ)^2 + 118098750*(m:ℤ) + 54453454), (1118250191520000*(m:ℤ)^4 + 4124858661000000*(m:ℤ)^3 + 5705719728578100*(m:ℤ)^2 + 3507755254946250*(m:ℤ) + 808685032600214), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 26209, k = m + 0. Witnesses: ['6930*k + 6556', '12806640*k**2 + 24224046*k + 11455081', '223650038304000*k**4 + 846078099451200*k**3 + 1200281716764900*k**2 + 756786545987934*k + 178934825885684'] -/
theorem cls_27720_26209 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 26209)*x*y - (27720*(m:ℤ) + 26209)*x*z - (27720*(m:ℤ) + 26209)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6556), (12806640*(m:ℤ)^2 + 24224046*(m:ℤ) + 11455081), (223650038304000*(m:ℤ)^4 + 846078099451200*(m:ℤ)^3 + 1200281716764900*(m:ℤ)^2 + 756786545987934*(m:ℤ) + 178934825885684), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 27169, k = m + 0. Witnesses: ['6930*k + 6798', '192099600*k**2 + 376721730*k + 184694862', '8731800*k**2 + 17123715*k + 8395221'] -/
theorem cls_27720_27169 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 27169)*x*y - (27720*(m:ℤ) + 27169)*x*z - (27720*(m:ℤ) + 27169)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6798), (192099600*(m:ℤ)^2 + 376721730*(m:ℤ) + 184694862), (8731800*(m:ℤ)^2 + 17123715*(m:ℤ) + 8395221), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 1009, k = m + 0. Witnesses: ['6930*k + 253', '64033200*k**2 + 4668510*k + 85096', '1118250191520000*k**4 + 163057982472000*k**3 + 8916187965300*k**2 + 216688891650*k + 1974822872'] -/
theorem cls_27720_1009 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 1009)*x*y - (27720*(m:ℤ) + 1009)*x*z - (27720*(m:ℤ) + 1009)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 253), (64033200*(m:ℤ)^2 + 4668510*(m:ℤ) + 85096), (1118250191520000*(m:ℤ)^4 + 163057982472000*(m:ℤ)^3 + 8916187965300*(m:ℤ)^2 + 216688891650*(m:ℤ) + 1974822872), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 3649, k = m + 0. Witnesses: ['6930*k + 913', '64033200*k**2 + 16865310*k + 1110516', '1118250191520000*k**4 + 589058055432000*k**3 + 116361336237300*k**2 + 10215908552850*k + 336338649372'] -/
theorem cls_27720_3649 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 3649)*x*y - (27720*(m:ℤ) + 3649)*x*z - (27720*(m:ℤ) + 3649)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 913), (64033200*(m:ℤ)^2 + 16865310*(m:ℤ) + 1110516), (1118250191520000*(m:ℤ)^4 + 589058055432000*(m:ℤ)^3 + 116361336237300*(m:ℤ)^2 + 10215908552850*(m:ℤ) + 336338649372), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 4201, k = m + 0. Witnesses: ['6930*k + 1056', '192099600*k**2 + 58385250*k + 4436256', '8731800*k**2 + 2653875*k + 201648'] -/
theorem cls_27720_4201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 4201)*x*y - (27720*(m:ℤ) + 4201)*x*z - (27720*(m:ℤ) + 4201)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1056), (192099600*(m:ℤ)^2 + 58385250*(m:ℤ) + 4436256), (8731800*(m:ℤ)^2 + 2653875*(m:ℤ) + 201648), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 8401, k = m + 0. Witnesses: ['6930*k + 2101', '64033200*k**2 + 38819550*k + 5883504', '1118250191520000*k**4 + 1355858186760000*k**3 + 616482655658100*k**2 + 124579039927650*k + 9440617566864'] -/
theorem cls_27720_8401 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 8401)*x*y - (27720*(m:ℤ) + 8401)*x*z - (27720*(m:ℤ) + 8401)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2101), (64033200*(m:ℤ)^2 + 38819550*(m:ℤ) + 5883504), (1118250191520000*(m:ℤ)^4 + 1355858186760000*(m:ℤ)^3 + 616482655658100*(m:ℤ)^2 + 124579039927650*(m:ℤ) + 9440617566864), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 10249, k = m + 0. Witnesses: ['6930*k + 2563', '64033200*k**2 + 47357310*k + 8756066', '1118250191520000*k**4 + 1654058237832000*k**3 + 917474298117300*k**2 + 226180170065850*k + 20909634461122'] -/
theorem cls_27720_10249 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 10249)*x*y - (27720*(m:ℤ) + 10249)*x*z - (27720*(m:ℤ) + 10249)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2563), (64033200*(m:ℤ)^2 + 47357310*(m:ℤ) + 8756066), (1118250191520000*(m:ℤ)^4 + 1654058237832000*(m:ℤ)^3 + 917474298117300*(m:ℤ)^2 + 226180170065850*(m:ℤ) + 20909634461122), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 12889, k = m + 0. Witnesses: ['6930*k + 3223', '64033200*k**2 + 59554110*k + 13847086', '1118250191520000*k**4 + 2080058310792000*k**3 + 1450919519349300*k**2 + 449809512895050*k + 52293201796022'] -/
theorem cls_27720_12889 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 12889)*x*y - (27720*(m:ℤ) + 12889)*x*z - (27720*(m:ℤ) + 12889)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3223), (64033200*(m:ℤ)^2 + 59554110*(m:ℤ) + 13847086), (1118250191520000*(m:ℤ)^4 + 2080058310792000*(m:ℤ)^3 + 1450919519349300*(m:ℤ)^2 + 449809512895050*(m:ℤ) + 52293201796022), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 13441, k = m + 0. Witnesses: ['6930*k + 3366', '192099600*k**2 + 186451650*k + 45242406', '8731800*k**2 + 8475075*k + 2056473'] -/
theorem cls_27720_13441 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 13441)*x*y - (27720*(m:ℤ) + 13441)*x*z - (27720*(m:ℤ) + 13441)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3366), (192099600*(m:ℤ)^2 + 186451650*(m:ℤ) + 45242406), (8731800*(m:ℤ)^2 + 8475075*(m:ℤ) + 2056473), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 17641, k = m + 0. Witnesses: ['6930*k + 4411', '64033200*k**2 + 81508350*k + 25938154', '1118250191520000*k**4 + 2846858442120000*k**3 + 2717840970098100*k**2 + 1153186900993050*k + 183487564860314'] -/
theorem cls_27720_17641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 17641)*x*y - (27720*(m:ℤ) + 17641)*x*z - (27720*(m:ℤ) + 17641)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4411), (64033200*(m:ℤ)^2 + 81508350*(m:ℤ) + 25938154), (1118250191520000*(m:ℤ)^4 + 2846858442120000*(m:ℤ)^3 + 2717840970098100*(m:ℤ)^2 + 1153186900993050*(m:ℤ) + 183487564860314), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 19489, k = m + 0. Witnesses: ['6930*k + 4873', '64033200*k**2 + 90046110*k + 31656636', '1118250191520000*k**4 + 3145058493192000*k**3 + 3317032663629300*k**2 + 1554849143128050*k + 273311587298772'] -/
theorem cls_27720_19489 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 19489)*x*y - (27720*(m:ℤ) + 19489)*x*z - (27720*(m:ℤ) + 19489)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4873), (64033200*(m:ℤ)^2 + 90046110*(m:ℤ) + 31656636), (1118250191520000*(m:ℤ)^4 + 3145058493192000*(m:ℤ)^3 + 3317032663629300*(m:ℤ)^2 + 1554849143128050*(m:ℤ) + 273311587298772), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 22129, k = m + 0. Witnesses: ['6930*k + 5533', '64033200*k**2 + 102242910*k + 40813256', '1118250191520000*k**4 + 3571058566152000*k**3 + 4276477957821300*k**2 + 2276108657765250*k + 454287740638072'] -/
theorem cls_27720_22129 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 22129)*x*y - (27720*(m:ℤ) + 22129)*x*z - (27720*(m:ℤ) + 22129)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5533), (64033200*(m:ℤ)^2 + 102242910*(m:ℤ) + 40813256), (1118250191520000*(m:ℤ)^4 + 3571058566152000*(m:ℤ)^3 + 4276477957821300*(m:ℤ)^2 + 2276108657765250*(m:ℤ) + 454287740638072), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 22681, k = m + 0. Witnesses: ['6930*k + 5676', '192099600*k**2 + 314518050*k + 128737356', '8731800*k**2 + 14296275*k + 5851698'] -/
theorem cls_27720_22681 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 22681)*x*y - (27720*(m:ℤ) + 22681)*x*z - (27720*(m:ℤ) + 22681)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5676), (192099600*(m:ℤ)^2 + 314518050*(m:ℤ) + 128737356), (8731800*(m:ℤ)^2 + 14296275*(m:ℤ) + 5851698), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 26881, k = m + 0. Witnesses: ['6930*k + 6721', '64033200*k**2 + 124197150*k + 60222404', '1118250191520000*k**4 + 4337858697480000*k**3 + 6310199539898100*k**2 + 4079700390138450*k + 989110288015564'] -/
theorem cls_27720_26881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 26881)*x*y - (27720*(m:ℤ) + 26881)*x*z - (27720*(m:ℤ) + 26881)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6721), (64033200*(m:ℤ)^2 + 124197150*(m:ℤ) + 60222404), (1118250191520000*(m:ℤ)^4 + 4337858697480000*(m:ℤ)^3 + 6310199539898100*(m:ℤ)^2 + 4079700390138450*(m:ℤ) + 989110288015564), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 1129, k = m + 0. Witnesses: ['6930*k + 286', '12806640*k**2 + 1050126*k + 21527', '223650038304000*k**4 + 36677960827200*k**3 + 2255634958500*k**2 + 61651847334*k + 631903558'] -/
theorem cls_27720_1129 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 1129)*x*y - (27720*(m:ℤ) + 1129)*x*z - (27720*(m:ℤ) + 1129)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 286), (12806640*(m:ℤ)^2 + 1050126*(m:ℤ) + 21527), (223650038304000*(m:ℤ)^4 + 36677960827200*(m:ℤ)^3 + 2255634958500*(m:ℤ)^2 + 61651847334*(m:ℤ) + 631903558), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 2881, k = m + 0. Witnesses: ['6930*k + 726', '192099600*k**2 + 40090050*k + 2091606', '8731800*k**2 + 1822275*k + 95073'] -/
theorem cls_27720_2881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 2881)*x*y - (27720*(m:ℤ) + 2881)*x*z - (27720*(m:ℤ) + 2881)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 726), (192099600*(m:ℤ)^2 + 40090050*(m:ℤ) + 2091606), (8731800*(m:ℤ)^2 + 1822275*(m:ℤ) + 95073), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 4561, k = m + 0. Witnesses: ['6930*k + 1144', '12806640*k**2 + 4221294*k + 347853', '223650038304000*k**4 + 147437979796800*k**3 + 36448595360100*k**2 + 4004695183566*k + 165001983432'] -/
theorem cls_27720_4561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 4561)*x*y - (27720*(m:ℤ) + 4561)*x*z - (27720*(m:ℤ) + 4561)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1144), (12806640*(m:ℤ)^2 + 4221294*(m:ℤ) + 347853), (223650038304000*(m:ℤ)^4 + 147437979796800*(m:ℤ)^3 + 36448595360100*(m:ℤ)^2 + 4004695183566*(m:ℤ) + 165001983432), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 6049, k = m + 0. Witnesses: ['6930*k + 1518', '192099600*k**2 + 83998530*k + 9182382', '8731800*k**2 + 3818115*k + 417381'] -/
theorem cls_27720_6049 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 6049)*x*y - (27720*(m:ℤ) + 6049)*x*z - (27720*(m:ℤ) + 6049)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1518), (192099600*(m:ℤ)^2 + 83998530*(m:ℤ) + 9182382), (8731800*(m:ℤ)^2 + 3818115*(m:ℤ) + 417381), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 6409, k = m + 0. Witnesses: ['6930*k + 1606', '12806640*k**2 + 5928846*k + 686191', '223650038304000*k**4 + 207077990011200*k**3 + 71900192340900*k**2 + 11095414340934*k + 642078525374'] -/
theorem cls_27720_6409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 6409)*x*y - (27720*(m:ℤ) + 6409)*x*z - (27720*(m:ℤ) + 6409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 1606), (12806640*(m:ℤ)^2 + 5928846*(m:ℤ) + 686191), (223650038304000*(m:ℤ)^4 + 207077990011200*(m:ℤ)^3 + 71900192340900*(m:ℤ)^2 + 11095414340934*(m:ℤ) + 642078525374), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 8521, k = m + 0. Witnesses: ['6930*k + 2134', '12806640*k**2 + 7880334*k + 1212255', '223650038304000*k**4 + 275238001684800*k**3 + 127022019963300*k**2 + 26053558373766*k + 2003947221870'] -/
theorem cls_27720_8521 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 8521)*x*y - (27720*(m:ℤ) + 8521)*x*z - (27720*(m:ℤ) + 8521)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2134), (12806640*(m:ℤ)^2 + 7880334*(m:ℤ) + 1212255), (223650038304000*(m:ℤ)^4 + 275238001684800*(m:ℤ)^3 + 127022019963300*(m:ℤ)^2 + 26053558373766*(m:ℤ) + 2003947221870), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 8929, k = m + 0. Witnesses: ['6930*k + 2233', '64033200*k**2 + 41258910*k + 6646156', '1118250191520000*k**4 + 1441058201352000*k**3 + 696394552461300*k**2 + 149570769059250*k + 12046735965572'] -/
theorem cls_27720_8929 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 8929)*x*y - (27720*(m:ℤ) + 8929)*x*z - (27720*(m:ℤ) + 8929)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2233), (64033200*(m:ℤ)^2 + 41258910*(m:ℤ) + 6646156), (1118250191520000*(m:ℤ)^4 + 1441058201352000*(m:ℤ)^3 + 696394552461300*(m:ℤ)^2 + 149570769059250*(m:ℤ) + 12046735965572), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 10369, k = m + 0. Witnesses: ['6930*k + 2596', '12806640*k**2 + 9587886*k + 1794529', '223650038304000*k**4 + 334878011899200*k**3 + 188033621321700*k**2 + 46924734436734*k + 4391363203436'] -/
theorem cls_27720_10369 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 10369)*x*y - (27720*(m:ℤ) + 10369)*x*z - (27720*(m:ℤ) + 10369)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 2596), (12806640*(m:ℤ)^2 + 9587886*(m:ℤ) + 1794529), (223650038304000*(m:ℤ)^4 + 334878011899200*(m:ℤ)^3 + 188033621321700*(m:ℤ)^2 + 46924734436734*(m:ℤ) + 4391363203436), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 12121, k = m + 0. Witnesses: ['6930*k + 3036', '192099600*k**2 + 168156450*k + 36799356', '8731800*k**2 + 7643475*k + 1672698'] -/
theorem cls_27720_12121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 12121)*x*y - (27720*(m:ℤ) + 12121)*x*z - (27720*(m:ℤ) + 12121)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3036), (192099600*(m:ℤ)^2 + 168156450*(m:ℤ) + 36799356), (8731800*(m:ℤ)^2 + 7643475*(m:ℤ) + 1672698), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 13801, k = m + 0. Witnesses: ['6930*k + 3454', '12806640*k**2 + 12759054*k + 3177911', '223650038304000*k**4 + 445638030868800*k**3 + 332986600692900*k**2 + 110583091030566*k + 13771521809254'] -/
theorem cls_27720_13801 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 13801)*x*y - (27720*(m:ℤ) + 13801)*x*z - (27720*(m:ℤ) + 13801)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3454), (12806640*(m:ℤ)^2 + 12759054*(m:ℤ) + 3177911), (223650038304000*(m:ℤ)^4 + 445638030868800*(m:ℤ)^3 + 332986600692900*(m:ℤ)^2 + 110583091030566*(m:ℤ) + 13771521809254), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 15289, k = m + 0. Witnesses: ['6930*k + 3828', '192099600*k**2 + 212064930*k + 58526292', '8731800*k**2 + 9639315*k + 2660286'] -/
theorem cls_27720_15289 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 15289)*x*y - (27720*(m:ℤ) + 15289)*x*z - (27720*(m:ℤ) + 15289)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3828), (192099600*(m:ℤ)^2 + 212064930*(m:ℤ) + 58526292), (8731800*(m:ℤ)^2 + 9639315*(m:ℤ) + 2660286), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 15649, k = m + 0. Witnesses: ['6930*k + 3916', '12806640*k**2 + 14466606*k + 4085433', '223650038304000*k**4 + 505278041083200*k**3 + 428078207888100*k**2 + 161188211579934*k + 22760127002052'] -/
theorem cls_27720_15649 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 15649)*x*y - (27720*(m:ℤ) + 15649)*x*z - (27720*(m:ℤ) + 15649)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 3916), (12806640*(m:ℤ)^2 + 14466606*(m:ℤ) + 4085433), (223650038304000*(m:ℤ)^4 + 505278041083200*(m:ℤ)^3 + 428078207888100*(m:ℤ)^2 + 161188211579934*(m:ℤ) + 22760127002052), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 17761, k = m + 0. Witnesses: ['6930*k + 4444', '12806640*k**2 + 16418094*k + 5261993', '223650038304000*k**4 + 573438052756800*k**3 + 551360047184100*k**2 + 235614244585566*k + 37757136099892'] -/
theorem cls_27720_17761 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 17761)*x*y - (27720*(m:ℤ) + 17761)*x*z - (27720*(m:ℤ) + 17761)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4444), (12806640*(m:ℤ)^2 + 16418094*(m:ℤ) + 5261993), (223650038304000*(m:ℤ)^4 + 573438052756800*(m:ℤ)^3 + 551360047184100*(m:ℤ)^2 + 235614244585566*(m:ℤ) + 37757136099892), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 18169, k = m + 0. Witnesses: ['6930*k + 4543', '64033200*k**2 + 83947710*k + 27513926', '1118250191520000*k**4 + 2932058456712000*k**3 + 2882952881493300*k**2 + 1259853232857450*k + 206458915377022'] -/
theorem cls_27720_18169 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 18169)*x*y - (27720*(m:ℤ) + 18169)*x*z - (27720*(m:ℤ) + 18169)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4543), (64033200*(m:ℤ)^2 + 83947710*(m:ℤ) + 27513926), (1118250191520000*(m:ℤ)^4 + 2932058456712000*(m:ℤ)^3 + 2882952881493300*(m:ℤ)^2 + 1259853232857450*(m:ℤ) + 206458915377022), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 19609, k = m + 0. Witnesses: ['6930*k + 4906', '12806640*k**2 + 18125646*k + 6413451', '223650038304000*k**4 + 633078062971200*k**3 + 672011658756900*k**2 + 317039824958934*k + 56089566853914'] -/
theorem cls_27720_19609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 19609)*x*y - (27720*(m:ℤ) + 19609)*x*z - (27720*(m:ℤ) + 19609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 4906), (12806640*(m:ℤ)^2 + 18125646*(m:ℤ) + 6413451), (223650038304000*(m:ℤ)^4 + 633078062971200*(m:ℤ)^3 + 672011658756900*(m:ℤ)^2 + 317039824958934*(m:ℤ) + 56089566853914), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 21361, k = m + 0. Witnesses: ['6930*k + 5346', '192099600*k**2 + 296222850*k + 114195906', '8731800*k**2 + 13464675*k + 5190723'] -/
theorem cls_27720_21361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 21361)*x*y - (27720*(m:ℤ) + 21361)*x*z - (27720*(m:ℤ) + 21361)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5346), (192099600*(m:ℤ)^2 + 296222850*(m:ℤ) + 114195906), (8731800*(m:ℤ)^2 + 13464675*(m:ℤ) + 5190723), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 23041, k = m + 0. Witnesses: ['6930*k + 5764', '12806640*k**2 + 21296814*k + 8853889', '223650038304000*k**4 + 743838081940800*k**3 + 927724657097700*k**2 + 514253507456766*k + 106897287179276'] -/
theorem cls_27720_23041 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 23041)*x*y - (27720*(m:ℤ) + 23041)*x*z - (27720*(m:ℤ) + 23041)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 5764), (12806640*(m:ℤ)^2 + 21296814*(m:ℤ) + 8853889), (223650038304000*(m:ℤ)^4 + 743838081940800*(m:ℤ)^3 + 927724657097700*(m:ℤ)^2 + 514253507456766*(m:ℤ) + 106897287179276), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 24529, k = m + 0. Witnesses: ['6930*k + 6138', '192099600*k**2 + 340131330*k + 150559002', '8731800*k**2 + 15460515*k + 6843591'] -/
theorem cls_27720_24529 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 24529)*x*y - (27720*(m:ℤ) + 24529)*x*z - (27720*(m:ℤ) + 24529)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6138), (192099600*(m:ℤ)^2 + 340131330*(m:ℤ) + 150559002), (8731800*(m:ℤ)^2 + 15460515*(m:ℤ) + 6843591), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 24889, k = m + 0. Witnesses: ['6930*k + 6226', '12806640*k**2 + 23004366*k + 10330595', '223650038304000*k**4 + 803478092155200*k**3 + 1082456274507300*k**2 + 648133036207734*k + 145528889288530'] -/
theorem cls_27720_24889 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 24889)*x*y - (27720*(m:ℤ) + 24889)*x*z - (27720*(m:ℤ) + 24889)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6226), (12806640*(m:ℤ)^2 + 23004366*(m:ℤ) + 10330595), (223650038304000*(m:ℤ)^4 + 803478092155200*(m:ℤ)^3 + 1082456274507300*(m:ℤ)^2 + 648133036207734*(m:ℤ) + 145528889288530), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 27001, k = m + 0. Witnesses: ['6930*k + 6754', '12806640*k**2 + 24955854*k + 12157651', '223650038304000*k**4 + 871638103828800*k**3 + 1273898125476900*k**2 + 827466965968566*k + 201557003075714'] -/
theorem cls_27720_27001 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 27001)*x*y - (27720*(m:ℤ) + 27001)*x*z - (27720*(m:ℤ) + 27001)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6754), (12806640*(m:ℤ)^2 + 24955854*(m:ℤ) + 12157651), (223650038304000*(m:ℤ)^4 + 871638103828800*(m:ℤ)^3 + 1273898125476900*(m:ℤ)^2 + 827466965968566*(m:ℤ) + 201557003075714), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 27409, k = m + 0. Witnesses: ['6930*k + 6853', '64033200*k**2 + 126636510*k + 62611296', '1118250191520000*k**4 + 4423058712072000*k**3 + 6560511465885300*k**2 + 4324841334463650*k + 1069138406515872'] -/
theorem cls_27720_27409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 27409)*x*y - (27720*(m:ℤ) + 27409)*x*z - (27720*(m:ℤ) + 27409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6930*(m:ℤ) + 6853), (64033200*(m:ℤ)^2 + 126636510*(m:ℤ) + 62611296), (1118250191520000*(m:ℤ)^4 + 4423058712072000*(m:ℤ)^3 + 6560511465885300*(m:ℤ)^2 + 4324841334463650*(m:ℤ) + 1069138406515872), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 105529, k = m + 0. Witnesses: ['90090*k + 26390', '6492966480*k**2 + 3803401602*k + 556982062', '1248647400*k**2 + 731423385*k + 107111935'] -/
theorem cls_360360_105529 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 105529)*x*y - (360360*(m:ℤ) + 105529)*x*z - (360360*(m:ℤ) + 105529)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 26390), (6492966480*(m:ℤ)^2 + 3803401602*(m:ℤ) + 556982062), (1248647400*(m:ℤ)^2 + 731423385*(m:ℤ) + 107111935), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 359881, k = m + 0. Witnesses: ['90090*k + 89973', '2951348400*k**2 + 5894940870*k + 2943597566', '7370387012308320000*k**4 + 29442810361916952000*k**3 + 44106185361297559500*k**2 + 29365487619198158610*k + 7331725607531199966'] -/
theorem cls_360360_359881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 359881)*x*y - (360360*(m:ℤ) + 359881)*x*z - (360360*(m:ℤ) + 359881)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 89973), (2951348400*(m:ℤ)^2 + 5894940870*(m:ℤ) + 2943597566), (7370387012308320000*(m:ℤ)^4 + 29442810361916952000*(m:ℤ)^3 + 44106185361297559500*(m:ℤ)^2 + 29365487619198158610*(m:ℤ) + 7331725607531199966), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 356689, k = m + 0. Witnesses: ['90090*k + 89180', '6492966480*k**2 + 12854203362*k + 6361905004', '1248647400*k**2 + 2471962185*k + 1223443270'] -/
theorem cls_360360_356689 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 356689)*x*y - (360360*(m:ℤ) + 356689)*x*z - (360360*(m:ℤ) + 356689)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 89180), (6492966480*(m:ℤ)^2 + 12854203362*(m:ℤ) + 6361905004), (1248647400*(m:ℤ)^2 + 2471962185*(m:ℤ) + 1223443270), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 90049, k = m + 0. Witnesses: ['90090*k + 22516', '16232416200*k**2 + 8113190085*k + 1013771642', '2497294800*k**2 + 1248183090*k + 155964868'] -/
theorem cls_360360_90049 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 90049)*x*y - (360360*(m:ℤ) + 90049)*x*z - (360360*(m:ℤ) + 90049)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 22516), (16232416200*(m:ℤ)^2 + 8113190085*(m:ℤ) + 1013771642), (2497294800*(m:ℤ)^2 + 1248183090*(m:ℤ) + 155964868), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 164929, k = m + 0. Witnesses: ['90090*k + 41236', '16232416200*k**2 + 14859129285*k + 3400506122', '2497294800*k**2 + 2286019890*k + 523154788'] -/
theorem cls_360360_164929 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 164929)*x*y - (360360*(m:ℤ) + 164929)*x*z - (360360*(m:ℤ) + 164929)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 41236), (16232416200*(m:ℤ)^2 + 14859129285*(m:ℤ) + 3400506122), (2497294800*(m:ℤ)^2 + 2286019890*(m:ℤ) + 523154788), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 167689, k = m + 0. Witnesses: ['7370387012308320000*k**4 + 13719318068992536000*k**3 + 9576482616569969100*k**2 + 2970961379329171410*k + 345636226933219950', '2951348400*k**2 + 2746835910*k + 639123758', '90090*k + 41925'] -/
theorem cls_360360_167689 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 167689)*x*y - (360360*(m:ℤ) + 167689)*x*z - (360360*(m:ℤ) + 167689)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(7370387012308320000*(m:ℤ)^4 + 13719318068992536000*(m:ℤ)^3 + 9576482616569969100*(m:ℤ)^2 + 2970961379329171410*(m:ℤ) + 345636226933219950), (2951348400*(m:ℤ)^2 + 2746835910*(m:ℤ) + 639123758), (90090*(m:ℤ) + 41925), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 298369, k = m + 0. Witnesses: ['90090*k + 74594', '64929664800*k**2 + 107521514100*k + 44513074372', '4994589600*k**2 + 8270885700*k + 3424082644'] -/
theorem cls_360360_298369 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 298369)*x*y - (360360*(m:ℤ) + 298369)*x*z - (360360*(m:ℤ) + 298369)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 74594), (64929664800*(m:ℤ)^2 + 107521514100*(m:ℤ) + 44513074372), (4994589600*(m:ℤ)^2 + 8270885700*(m:ℤ) + 3424082644), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 68161, k = m + 0. Witnesses: ['90090*k + 17043', '7370387012308320000*k**4 + 5576795274442392000*k**3 + 1582378517146927500*k**2 + 199550829028979610*k + 9436869779222496', '2951348400*k**2 + 1116567270*k + 105606176'] -/
theorem cls_360360_68161 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 68161)*x*y - (360360*(m:ℤ) + 68161)*x*z - (360360*(m:ℤ) + 68161)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 17043), (7370387012308320000*(m:ℤ)^4 + 5576795274442392000*(m:ℤ)^3 + 1582378517146927500*(m:ℤ)^2 + 199550829028979610*(m:ℤ) + 9436869779222496), (2951348400*(m:ℤ)^2 + 1116567270*(m:ℤ) + 105606176), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 332161, k = m + 0. Witnesses: ['16232416200*k**2 + 29925060165*k + 13791989042', '90090*k + 83044', '2497294800*k**2 + 4603855410*k + 2121844468'] -/
theorem cls_360360_332161 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 332161)*x*y - (360360*(m:ℤ) + 332161)*x*z - (360360*(m:ℤ) + 332161)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 29925060165*(m:ℤ) + 13791989042), (90090*(m:ℤ) + 83044), (2497294800*(m:ℤ)^2 + 4603855410*(m:ℤ) + 2121844468), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 314689, k = m + 0. Witnesses: ['2497294800*k**2 + 4361693490*k + 1904497828', '90090*k + 78676', '16232416200*k**2 + 28351007685*k + 12379235882'] -/
theorem cls_360360_314689 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 314689)*x*y - (360360*(m:ℤ) + 314689)*x*z - (360360*(m:ℤ) + 314689)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 4361693490*(m:ℤ) + 1904497828), (90090*(m:ℤ) + 78676), (16232416200*(m:ℤ)^2 + 28351007685*(m:ℤ) + 12379235882), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 101809, k = m + 0. Witnesses: ['5791018366813680000*k**4 + 6544544982475500000*k**3 + 2773545150183157350*k**2 + 522406420107536250*k + 36898867695608776', '90090*k + 25454', '4637833200*k**2 + 2620653750*k + 370206616'] -/
theorem cls_360360_101809 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 101809)*x*y - (360360*(m:ℤ) + 101809)*x*z - (360360*(m:ℤ) + 101809)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5791018366813680000*(m:ℤ)^4 + 6544544982475500000*(m:ℤ)^3 + 2773545150183157350*(m:ℤ)^2 + 522406420107536250*(m:ℤ) + 36898867695608776), (90090*(m:ℤ) + 25454), (4637833200*(m:ℤ)^2 + 2620653750*(m:ℤ) + 370206616), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 84121, k = m + 0. Witnesses: ['2497294800*k**2 + 1166021010*k + 136107778', '90090*k + 21034', '16232416200*k**2 + 7579136565*k + 884700557'] -/
theorem cls_360360_84121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 84121)*x*y - (360360*(m:ℤ) + 84121)*x*z - (360360*(m:ℤ) + 84121)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 1166021010*(m:ℤ) + 136107778), (90090*(m:ℤ) + 21034), (16232416200*(m:ℤ)^2 + 7579136565*(m:ℤ) + 884700557), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 3889, k = m + 0. Witnesses: ['90090*k + 975', '7370387012308320000*k**4 + 318614410250136000*k**3 + 5165017086329100*k**2 + 37213074490410*k + 100542705900', '2951348400*k**2 + 63791910*k + 344708'] -/
theorem cls_360360_3889 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 3889)*x*y - (360360*(m:ℤ) + 3889)*x*z - (360360*(m:ℤ) + 3889)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 975), (7370387012308320000*(m:ℤ)^4 + 318614410250136000*(m:ℤ)^3 + 5165017086329100*(m:ℤ)^2 + 37213074490410*(m:ℤ) + 100542705900), (2951348400*(m:ℤ)^2 + 63791910*(m:ℤ) + 344708), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 342049, k = m + 0. Witnesses: ['90090*k + 85514', '5791018366813680000*k**4 + 21987260627311980000*k**3 + 31305350759970637350*k**2 + 19809955772468626050*k + 4700885849681182876', '4637833200*k**2 + 8804431350*k + 4178568316'] -/
theorem cls_360360_342049 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 342049)*x*y - (360360*(m:ℤ) + 342049)*x*z - (360360*(m:ℤ) + 342049)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 85514), (5791018366813680000*(m:ℤ)^4 + 21987260627311980000*(m:ℤ)^3 + 31305350759970637350*(m:ℤ)^2 + 19809955772468626050*(m:ℤ) + 4700885849681182876), (4637833200*(m:ℤ)^2 + 8804431350*(m:ℤ) + 4178568316), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 204241, k = m + 0. Witnesses: ['16232416200*k**2 + 18400747365*k + 5214681212', '2497294800*k**2 + 2830884210*k + 802258648', '90090*k + 51064'] -/
theorem cls_360360_204241 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 204241)*x*y - (360360*(m:ℤ) + 204241)*x*z - (360360*(m:ℤ) + 204241)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 18400747365*(m:ℤ) + 5214681212), (2497294800*(m:ℤ)^2 + 2830884210*(m:ℤ) + 802258648), (90090*(m:ℤ) + 51064), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 271321, k = m + 0. Witnesses: ['16232416200*k**2 + 24443984565*k + 9202394357', '2497294800*k**2 + 3760613010*k + 1415752978', '90090*k + 67834'] -/
theorem cls_360360_271321 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 271321)*x*y - (360360*(m:ℤ) + 271321)*x*z - (360360*(m:ℤ) + 271321)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 24443984565*(m:ℤ) + 9202394357), (2497294800*(m:ℤ)^2 + 3760613010*(m:ℤ) + 1415752978), (90090*(m:ℤ) + 67834), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 219409, k = m + 0. Witnesses: ['6492966480*k**2 + 7907181282*k + 2407355548', '1248647400*k**2 + 1520611785*k + 462952990', '90090*k + 54860'] -/
theorem cls_360360_219409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 219409)*x*y - (360360*(m:ℤ) + 219409)*x*z - (360360*(m:ℤ) + 219409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6492966480*(m:ℤ)^2 + 7907181282*(m:ℤ) + 2407355548), (1248647400*(m:ℤ)^2 + 1520611785*(m:ℤ) + 462952990), (90090*(m:ℤ) + 54860), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 130201, k = m + 0. Witnesses: ['90090*k + 32552', '64929664800*k**2 + 46920493620*k + 8476605904', '4994589600*k**2 + 3609268740*k + 652046608'] -/
theorem cls_360360_130201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 130201)*x*y - (360360*(m:ℤ) + 130201)*x*z - (360360*(m:ℤ) + 130201)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 32552), (64929664800*(m:ℤ)^2 + 46920493620*(m:ℤ) + 8476605904), (4994589600*(m:ℤ)^2 + 3609268740*(m:ℤ) + 652046608), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 228769, k = m + 0. Witnesses: ['1248647400*k**2 + 1585476585*k + 503291800', '6492966480*k**2 + 8244478242*k + 2617117360', '90090*k + 57200'] -/
theorem cls_360360_228769 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 228769)*x*y - (360360*(m:ℤ) + 228769)*x*z - (360360*(m:ℤ) + 228769)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1248647400*(m:ℤ)^2 + 1585476585*(m:ℤ) + 503291800), (6492966480*(m:ℤ)^2 + 8244478242*(m:ℤ) + 2617117360), (90090*(m:ℤ) + 57200), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 10081, k = m + 0. Witnesses: ['5791018366813680000*k**4 + 648235372628844000*k**3 + 27210832779680550*k**2 + 507654779796450*k + 3551619649708', '4637833200*k**2 + 259575030*k + 3632044', '90090*k + 2522'] -/
theorem cls_360360_10081 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 10081)*x*y - (360360*(m:ℤ) + 10081)*x*z - (360360*(m:ℤ) + 10081)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5791018366813680000*(m:ℤ)^4 + 648235372628844000*(m:ℤ)^3 + 27210832779680550*(m:ℤ)^2 + 507654779796450*(m:ℤ) + 3551619649708), (4637833200*(m:ℤ)^2 + 259575030*(m:ℤ) + 3632044), (90090*(m:ℤ) + 2522), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 23809, k = m + 0. Witnesses: ['11582036733627360000*k**4 + 3061352533239000000*k**3 + 303440133978481500*k**2 + 13367499735768750*k + 220830277484154', '4637833200*k**2 + 612933750*k + 20251257', '90090*k + 5954'] -/
theorem cls_360360_23809 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 23809)*x*y - (360360*(m:ℤ) + 23809)*x*z - (360360*(m:ℤ) + 23809)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(11582036733627360000*(m:ℤ)^4 + 3061352533239000000*(m:ℤ)^3 + 303440133978481500*(m:ℤ)^2 + 13367499735768750*(m:ℤ) + 220830277484154), (4637833200*(m:ℤ)^2 + 612933750*(m:ℤ) + 20251257), (90090*(m:ℤ) + 5954), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 85369, k = m + 0. Witnesses: ['2497294800*k**2 + 1183318290*k + 140175898', '16232416200*k**2 + 7691568885*k + 911143337', '90090*k + 21346'] -/
theorem cls_360360_85369 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 85369)*x*y - (360360*(m:ℤ) + 85369)*x*z - (360360*(m:ℤ) + 85369)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 1183318290*(m:ℤ) + 140175898), (16232416200*(m:ℤ)^2 + 7691568885*(m:ℤ) + 911143337), (90090*(m:ℤ) + 21346), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 303361, k = m + 0. Witnesses: ['11582036733627360000*k**4 + 39000763488494808000*k**3 + 49248447868359639900*k**2 + 27639454554425412270*k + 5816981152478595450', '4637833200*k**2 + 7808602230*k + 3286786425', '90090*k + 75842'] -/
theorem cls_360360_303361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 303361)*x*y - (360360*(m:ℤ) + 303361)*x*z - (360360*(m:ℤ) + 303361)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(11582036733627360000*(m:ℤ)^4 + 39000763488494808000*(m:ℤ)^3 + 49248447868359639900*(m:ℤ)^2 + 27639454554425412270*(m:ℤ) + 5816981152478595450), (4637833200*(m:ℤ)^2 + 7808602230*(m:ℤ) + 3286786425), (90090*(m:ℤ) + 75842), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 141409, k = m + 0. Witnesses: ['90090*k + 35360', '6492966480*k**2 + 5096373282*k + 1000044448', '1248647400*k**2 + 980071785*k + 192316240'] -/
theorem cls_360360_141409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 141409)*x*y - (360360*(m:ℤ) + 141409)*x*z - (360360*(m:ℤ) + 141409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 35360), (6492966480*(m:ℤ)^2 + 5096373282*(m:ℤ) + 1000044448), (1248647400*(m:ℤ)^2 + 980071785*(m:ℤ) + 192316240), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 151201, k = m + 0. Witnesses: ['90090*k + 37804', '16232416200*k**2 + 13622373765*k + 2858001302', '2497294800*k**2 + 2095749810*k + 439692508'] -/
theorem cls_360360_151201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 151201)*x*y - (360360*(m:ℤ) + 151201)*x*z - (360360*(m:ℤ) + 151201)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 37804), (16232416200*(m:ℤ)^2 + 13622373765*(m:ℤ) + 2858001302), (2497294800*(m:ℤ)^2 + 2095749810*(m:ℤ) + 439692508), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 141121, k = m + 0. Witnesses: ['90090*k + 35282', '4637833200*k**2 + 3632544630*k + 711290164', '5791018366813680000*k**4 + 9071534815266924000*k**3 + 5328903662541008550*k**2 + 1391273293234388850*k + 136212917820326308'] -/
theorem cls_360360_141121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 141121)*x*y - (360360*(m:ℤ) + 141121)*x*z - (360360*(m:ℤ) + 141121)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 35282), (4637833200*(m:ℤ)^2 + 3632544630*(m:ℤ) + 711290164), (5791018366813680000*(m:ℤ)^4 + 9071534815266924000*(m:ℤ)^3 + 5328903662541008550*(m:ℤ)^2 + 1391273293234388850*(m:ℤ) + 136212917820326308), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 63121, k = m + 0. Witnesses: ['90090*k + 15782', '4637833200*k**2 + 1624824630*k + 142310805', '11582036733627360000*k**4 + 8115332198821848000*k**3 + 2132352181042983900*k**2 + 249017030306543070*k + 10905119591399670'] -/
theorem cls_360360_63121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 63121)*x*y - (360360*(m:ℤ) + 63121)*x*z - (360360*(m:ℤ) + 63121)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 15782), (4637833200*(m:ℤ)^2 + 1624824630*(m:ℤ) + 142310805), (11582036733627360000*(m:ℤ)^4 + 8115332198821848000*(m:ℤ)^3 + 2132352181042983900*(m:ℤ)^2 + 249017030306543070*(m:ℤ) + 10905119591399670), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 253849, k = m + 0. Witnesses: ['90090*k + 63466', '16232416200*k**2 + 22869932085*k + 8055390317', '2497294800*k**2 + 3518451090*k + 1239290818'] -/
theorem cls_360360_253849 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 253849)*x*y - (360360*(m:ℤ) + 253849)*x*z - (360360*(m:ℤ) + 253849)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 63466), (16232416200*(m:ℤ)^2 + 22869932085*(m:ℤ) + 8055390317), (2497294800*(m:ℤ)^2 + 3518451090*(m:ℤ) + 1239290818), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 19849, k = m + 0. Witnesses: ['16232416200*k**2 + 1788872085*k + 49285067', '90090*k + 4966', '2497294800*k**2 + 275211090*k + 7582318'] -/
theorem cls_360360_19849 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 19849)*x*y - (360360*(m:ℤ) + 19849)*x*z - (360360*(m:ℤ) + 19849)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 1788872085*(m:ℤ) + 49285067), (90090*(m:ℤ) + 4966), (2497294800*(m:ℤ)^2 + 275211090*(m:ℤ) + 7582318), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 206641, k = m + 0. Witnesses: ['4637833200*k**2 + 5319029430*k + 1525069624', '90090*k + 51662', '5791018366813680000*k**4 + 13283184536585964000*k**3 + 11425645303955432550*k**2 + 4367940878525989050*k + 626186979487719208'] -/
theorem cls_360360_206641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 206641)*x*y - (360360*(m:ℤ) + 206641)*x*z - (360360*(m:ℤ) + 206641)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4637833200*(m:ℤ)^2 + 5319029430*(m:ℤ) + 1525069624), (90090*(m:ℤ) + 51662), (5791018366813680000*(m:ℤ)^4 + 13283184536585964000*(m:ℤ)^3 + 11425645303955432550*(m:ℤ)^2 + 4367940878525989050*(m:ℤ) + 626186979487719208), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 74761, k = m + 0. Witnesses: ['90090*k + 18694', '2497294800*k**2 + 1036291410*k + 107506318', '16232416200*k**2 + 6735894165*k + 698791067'] -/
theorem cls_360360_74761 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 74761)*x*y - (360360*(m:ℤ) + 74761)*x*z - (360360*(m:ℤ) + 74761)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 18694), (2497294800*(m:ℤ)^2 + 1036291410*(m:ℤ) + 107506318), (16232416200*(m:ℤ)^2 + 6735894165*(m:ℤ) + 698791067), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 252289, k = m + 0. Witnesses: ['2497294800*k**2 + 3496829490*k + 1224106228', '90090*k + 63076', '16232416200*k**2 + 22729391685*k + 7956690482'] -/
theorem cls_360360_252289 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 252289)*x*y - (360360*(m:ℤ) + 252289)*x*z - (360360*(m:ℤ) + 252289)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 3496829490*(m:ℤ) + 1224106228), (90090*(m:ℤ) + 63076), (16232416200*(m:ℤ)^2 + 22729391685*(m:ℤ) + 7956690482), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 25369, k = m + 0. Witnesses: ['4637833200*k**2 + 653088150*k + 22991566', '90090*k + 6344', '5791018366813680000*k**4 + 1630953640936620000*k**3 + 172250133642937350*k**2 + 8085278972434950*k + 142318621236376'] -/
theorem cls_360360_25369 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 25369)*x*y - (360360*(m:ℤ) + 25369)*x*z - (360360*(m:ℤ) + 25369)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4637833200*(m:ℤ)^2 + 653088150*(m:ℤ) + 22991566), (90090*(m:ℤ) + 6344), (5791018366813680000*(m:ℤ)^4 + 1630953640936620000*(m:ℤ)^3 + 172250133642937350*(m:ℤ)^2 + 8085278972434950*(m:ℤ) + 142318621236376), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 52201, k = m + 0. Witnesses: ['4637833200*k**2 + 1343743830*k + 97332495', '90090*k + 13052', '11582036733627360000*k**4 + 6711448958382168000*k**3 + 1458407582988255900*k**2 + 140850702856762470*k + 5101176985780980'] -/
theorem cls_360360_52201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 52201)*x*y - (360360*(m:ℤ) + 52201)*x*z - (360360*(m:ℤ) + 52201)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4637833200*(m:ℤ)^2 + 1343743830*(m:ℤ) + 97332495), (90090*(m:ℤ) + 13052), (11582036733627360000*(m:ℤ)^4 + 6711448958382168000*(m:ℤ)^3 + 1458407582988255900*(m:ℤ)^2 + 140850702856762470*(m:ℤ) + 5101176985780980), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 225649, k = m + 0. Witnesses: ['6492966480*k**2 + 8132045922*k + 2546223316', '1248647400*k**2 + 1563854985*k + 489658330', '90090*k + 56420'] -/
theorem cls_360360_225649 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 225649)*x*y - (360360*(m:ℤ) + 225649)*x*z - (360360*(m:ℤ) + 225649)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6492966480*(m:ℤ)^2 + 8132045922*(m:ℤ) + 2546223316), (1248647400*(m:ℤ)^2 + 1563854985*(m:ℤ) + 489658330), (90090*(m:ℤ) + 56420), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 316201, k = m + 0. Witnesses: ['2951348400*k**2 + 5179462470*k + 2272421606', '7370387012308320000*k**4 + 25869289386252312000*k**3 + 34049439952539511500*k**2 + 19918330251318290610*k + 4369453806156179286', '90090*k + 79053'] -/
theorem cls_360360_316201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 316201)*x*y - (360360*(m:ℤ) + 316201)*x*z - (360360*(m:ℤ) + 316201)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 5179462470*(m:ℤ) + 2272421606), (7370387012308320000*(m:ℤ)^4 + 25869289386252312000*(m:ℤ)^3 + 34049439952539511500*(m:ℤ)^2 + 19918330251318290610*(m:ℤ) + 4369453806156179286), (90090*(m:ℤ) + 79053), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 166489, k = m + 0. Witnesses: ['16232416200*k**2 + 14999669685*k + 3465135557', '2497294800*k**2 + 2307641490*k + 533097778', '90090*k + 41626'] -/
theorem cls_360360_166489 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 166489)*x*y - (360360*(m:ℤ) + 166489)*x*z - (360360*(m:ℤ) + 166489)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 14999669685*(m:ℤ) + 3465135557), (2497294800*(m:ℤ)^2 + 2307641490*(m:ℤ) + 533097778), (90090*(m:ℤ) + 41626), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 339529, k = m + 0. Witnesses: ['1248647400*k**2 + 2353043385*k + 1108562185', '6492966480*k**2 + 12235825602*k + 5764523362', '90090*k + 84890'] -/
theorem cls_360360_339529 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 339529)*x*y - (360360*(m:ℤ) + 339529)*x*z - (360360*(m:ℤ) + 339529)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1248647400*(m:ℤ)^2 + 2353043385*(m:ℤ) + 1108562185), (6492966480*(m:ℤ)^2 + 12235825602*(m:ℤ) + 5764523362), (90090*(m:ℤ) + 84890), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 198529, k = m + 0. Witnesses: ['4637833200*k**2 + 5110226550*k + 1407684057', '11582036733627360000*k**4 + 25523484380273880000*k**3 + 21092412434715121500*k**2 + 7746937086374664750*k + 1067001600924920154', '90090*k + 49634'] -/
theorem cls_360360_198529 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 198529)*x*y - (360360*(m:ℤ) + 198529)*x*z - (360360*(m:ℤ) + 198529)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4637833200*(m:ℤ)^2 + 5110226550*(m:ℤ) + 1407684057), (11582036733627360000*(m:ℤ)^4 + 25523484380273880000*(m:ℤ)^3 + 21092412434715121500*(m:ℤ)^2 + 7746937086374664750*(m:ℤ) + 1067001600924920154), (90090*(m:ℤ) + 49634), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 160561, k = m + 0. Witnesses: ['16232416200*k**2 + 14465616165*k + 3222780392', '2497294800*k**2 + 2225479410*k + 495812368', '90090*k + 40144'] -/
theorem cls_360360_160561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 160561)*x*y - (360360*(m:ℤ) + 160561)*x*z - (360360*(m:ℤ) + 160561)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 14465616165*(m:ℤ) + 3222780392), (2497294800*(m:ℤ)^2 + 2225479410*(m:ℤ) + 495812368), (90090*(m:ℤ) + 40144), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 286609, k = m + 0. Witnesses: ['16232416200*k**2 + 25821280485*k + 10268627252', '2497294800*k**2 + 3972504690*k + 1579788808', '90090*k + 71656'] -/
theorem cls_360360_286609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 286609)*x*y - (360360*(m:ℤ) + 286609)*x*z - (360360*(m:ℤ) + 286609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 25821280485*(m:ℤ) + 10268627252), (2497294800*(m:ℤ)^2 + 3972504690*(m:ℤ) + 1579788808), (90090*(m:ℤ) + 71656), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 347089, k = m + 0. Witnesses: ['2951348400*k**2 + 5685407910*k + 2738058908', '7370387012308320000*k**4 + 28396279219043736000*k**3 + 41026441630363289100*k**2 + 26344122995773174410*k + 6343587106528070100', '90090*k + 86775'] -/
theorem cls_360360_347089 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 347089)*x*y - (360360*(m:ℤ) + 347089)*x*z - (360360*(m:ℤ) + 347089)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 5685407910*(m:ℤ) + 2738058908), (7370387012308320000*(m:ℤ)^4 + 28396279219043736000*(m:ℤ)^3 + 41026441630363289100*(m:ℤ)^2 + 26344122995773174410*(m:ℤ) + 6343587106528070100), (90090*(m:ℤ) + 86775), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 295969, k = m + 0. Witnesses: ['16232416200*k**2 + 26664522885*k + 10950261062', '2497294800*k**2 + 4102234290*k + 1684655548', '90090*k + 73996'] -/
theorem cls_360360_295969 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 295969)*x*y - (360360*(m:ℤ) + 295969)*x*z - (360360*(m:ℤ) + 295969)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 26664522885*(m:ℤ) + 10950261062), (2497294800*(m:ℤ)^2 + 4102234290*(m:ℤ) + 1684655548), (90090*(m:ℤ) + 73996), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 31609, k = m + 0. Witnesses: ['90090*k + 7904', '64929664800*k**2 + 11391880500*k + 499675072', '4994589600*k**2 + 876298500*k + 38436544'] -/
theorem cls_360360_31609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 31609)*x*y - (360360*(m:ℤ) + 31609)*x*z - (360360*(m:ℤ) + 31609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 7904), (64929664800*(m:ℤ)^2 + 11391880500*(m:ℤ) + 499675072), (4994589600*(m:ℤ)^2 + 876298500*(m:ℤ) + 38436544), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 105961, k = m + 0. Witnesses: ['16232416200*k**2 + 9546702165*k + 1403665367', '90090*k + 26494', '2497294800*k**2 + 1468723410*k + 215948518'] -/
theorem cls_360360_105961 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 105961)*x*y - (360360*(m:ℤ) + 105961)*x*z - (360360*(m:ℤ) + 105961)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 9546702165*(m:ℤ) + 1403665367), (90090*(m:ℤ) + 26494), (2497294800*(m:ℤ)^2 + 1468723410*(m:ℤ) + 215948518), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 43129, k = m + 0. Witnesses: ['6492966480*k**2 + 1554755202*k + 93072382', '90090*k + 10790', '1248647400*k**2 + 298991385*k + 17898535'] -/
theorem cls_360360_43129 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 43129)*x*y - (360360*(m:ℤ) + 43129)*x*z - (360360*(m:ℤ) + 43129)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6492966480*(m:ℤ)^2 + 1554755202*(m:ℤ) + 93072382), (90090*(m:ℤ) + 10790), (1248647400*(m:ℤ)^2 + 298991385*(m:ℤ) + 17898535), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 13609, k = m + 0. Witnesses: ['90090*k + 3406', '16232416200*k**2 + 1226710485*k + 23176127', '2497294800*k**2 + 188724690*k + 3565558'] -/
theorem cls_360360_13609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 13609)*x*y - (360360*(m:ℤ) + 13609)*x*z - (360360*(m:ℤ) + 13609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 3406), (16232416200*(m:ℤ)^2 + 1226710485*(m:ℤ) + 23176127), (2497294800*(m:ℤ)^2 + 188724690*(m:ℤ) + 3565558), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 272449, k = m + 0. Witnesses: ['90090*k + 68120', '6492966480*k**2 + 9818530722*k + 3711845176', '1248647400*k**2 + 1888178985*k + 713816380'] -/
theorem cls_360360_272449 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 272449)*x*y - (360360*(m:ℤ) + 272449)*x*z - (360360*(m:ℤ) + 272449)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 68120), (6492966480*(m:ℤ)^2 + 9818530722*(m:ℤ) + 3711845176), (1248647400*(m:ℤ)^2 + 1888178985*(m:ℤ) + 713816380), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 261241, k = m + 0. Witnesses: ['90090*k + 65312', '4994589600*k**2 + 7241697540*k + 2624949568', '64929664800*k**2 + 94142068020*k + 34124344384'] -/
theorem cls_360360_261241 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 261241)*x*y - (360360*(m:ℤ) + 261241)*x*z - (360360*(m:ℤ) + 261241)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 65312), (4994589600*(m:ℤ)^2 + 7241697540*(m:ℤ) + 2624949568), (64929664800*(m:ℤ)^2 + 94142068020*(m:ℤ) + 34124344384), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 132169, k = m + 0. Witnesses: ['16232416200*k**2 + 11907780885*k + 2183828387', '90090*k + 33046', '2497294800*k**2 + 1831966290*k + 335973598'] -/
theorem cls_360360_132169 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 132169)*x*y - (360360*(m:ℤ) + 132169)*x*z - (360360*(m:ℤ) + 132169)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 11907780885*(m:ℤ) + 2183828387), (90090*(m:ℤ) + 33046), (2497294800*(m:ℤ)^2 + 1831966290*(m:ℤ) + 335973598), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 140809, k = m + 0. Witnesses: ['64929664800*k**2 + 50743192500*k + 9914080072', '90090*k + 35204', '4994589600*k**2 + 3903322500*k + 762621544'] -/
theorem cls_360360_140809 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 140809)*x*y - (360360*(m:ℤ) + 140809)*x*z - (360360*(m:ℤ) + 140809)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(64929664800*(m:ℤ)^2 + 50743192500*(m:ℤ) + 9914080072), (90090*(m:ℤ) + 35204), (4994589600*(m:ℤ)^2 + 3903322500*(m:ℤ) + 762621544), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 184801, k = m + 0. Witnesses: ['64929664800*k**2 + 66596149620*k + 17076351604', '90090*k + 46202', '4994589600*k**2 + 5122780740*k + 1313565508'] -/
theorem cls_360360_184801 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 184801)*x*y - (360360*(m:ℤ) + 184801)*x*z - (360360*(m:ℤ) + 184801)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(64929664800*(m:ℤ)^2 + 66596149620*(m:ℤ) + 17076351604), (90090*(m:ℤ) + 46202), (4994589600*(m:ℤ)^2 + 5122780740*(m:ℤ) + 1313565508), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 143089, k = m + 0. Witnesses: ['90090*k + 35776', '2497294800*k**2 + 1983317490*k + 393780928', '16232416200*k**2 + 12891563685*k + 2559576032'] -/
theorem cls_360360_143089 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 143089)*x*y - (360360*(m:ℤ) + 143089)*x*z - (360360*(m:ℤ) + 143089)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 35776), (2497294800*(m:ℤ)^2 + 1983317490*(m:ℤ) + 393780928), (16232416200*(m:ℤ)^2 + 12891563685*(m:ℤ) + 2559576032), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 150529, k = m + 0. Witnesses: ['90090*k + 37635', '7370387012308320000*k**4 + 12315434828552856000*k**3 + 7716857409602441100*k**2 + 2149060701484725210*k + 224433745495461840', '2951348400*k**2 + 2465755110*k + 515014448'] -/
theorem cls_360360_150529 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 150529)*x*y - (360360*(m:ℤ) + 150529)*x*z - (360360*(m:ℤ) + 150529)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 37635), (7370387012308320000*(m:ℤ)^4 + 12315434828552856000*(m:ℤ)^3 + 7716857409602441100*(m:ℤ)^2 + 2149060701484725210*(m:ℤ) + 224433745495461840), (2951348400*(m:ℤ)^2 + 2465755110*(m:ℤ) + 515014448), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 313009, k = m + 0. Witnesses: ['90090*k + 78260', '1248647400*k**2 + 2169259785*k + 942157090', '6492966480*k**2 + 11280150882*k + 4899216868'] -/
theorem cls_360360_313009 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 313009)*x*y - (360360*(m:ℤ) + 313009)*x*z - (360360*(m:ℤ) + 313009)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 78260), (1248647400*(m:ℤ)^2 + 2169259785*(m:ℤ) + 942157090), (6492966480*(m:ℤ)^2 + 11280150882*(m:ℤ) + 4899216868), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 188281, k = m + 0. Witnesses: ['2951348400*k**2 + 3084132870*k + 805722866', '7370387012308320000*k**4 + 15403977957520152000*k**3 + 12072765133128199500*k**2 + 4205310785616368610*k + 549314053405645866', '90090*k + 47073'] -/
theorem cls_360360_188281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 188281)*x*y - (360360*(m:ℤ) + 188281)*x*z - (360360*(m:ℤ) + 188281)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 3084132870*(m:ℤ) + 805722866), (7370387012308320000*(m:ℤ)^4 + 15403977957520152000*(m:ℤ)^3 + 12072765133128199500*(m:ℤ)^2 + 4205310785616368610*(m:ℤ) + 549314053405645866), (90090*(m:ℤ) + 47073), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 135601, k = m + 0. Witnesses: ['2497294800*k**2 + 1879533810*k + 353647408', '16232416200*k**2 + 12216969765*k + 2298708152', '90090*k + 33904'] -/
theorem cls_360360_135601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 135601)*x*y - (360360*(m:ℤ) + 135601)*x*z - (360360*(m:ℤ) + 135601)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 1879533810*(m:ℤ) + 353647408), (16232416200*(m:ℤ)^2 + 12216969765*(m:ℤ) + 2298708152), (90090*(m:ℤ) + 33904), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 238561, k = m + 0. Witnesses: ['2497294800*k**2 + 3306559410*k + 1094517868', '16232416200*k**2 + 21492636165*k + 7114366142', '90090*k + 59644'] -/
theorem cls_360360_238561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 238561)*x*y - (360360*(m:ℤ) + 238561)*x*z - (360360*(m:ℤ) + 238561)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 3306559410*(m:ℤ) + 1094517868), (16232416200*(m:ℤ)^2 + 21492636165*(m:ℤ) + 7114366142), (90090*(m:ℤ) + 59644), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 114601, k = m + 0. Witnesses: ['4994589600*k**2 + 3176836740*k + 505161208', '90090*k + 28652', '64929664800*k**2 + 41298877620*k + 6567095704'] -/
theorem cls_360360_114601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 114601)*x*y - (360360*(m:ℤ) + 114601)*x*z - (360360*(m:ℤ) + 114601)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4994589600*(m:ℤ)^2 + 3176836740*(m:ℤ) + 505161208), (90090*(m:ℤ) + 28652), (64929664800*(m:ℤ)^2 + 41298877620*(m:ℤ) + 6567095704), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 264049, k = m + 0. Witnesses: ['90090*k + 66014', '4637833200*k**2 + 6796711350*k + 2490132957', '11582036733627360000*k**4 + 33946783822911960000*k**3 + 37311576490129441500*k**2 + 18226616073658170750*k + 3338871920953170654'] -/
theorem cls_360360_264049 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 264049)*x*y - (360360*(m:ℤ) + 264049)*x*z - (360360*(m:ℤ) + 264049)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 66014), (4637833200*(m:ℤ)^2 + 6796711350*(m:ℤ) + 2490132957), (11582036733627360000*(m:ℤ)^4 + 33946783822911960000*(m:ℤ)^3 + 37311576490129441500*(m:ℤ)^2 + 18226616073658170750*(m:ℤ) + 3338871920953170654), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 57289, k = m + 0. Witnesses: ['90090*k + 14326', '16232416200*k**2 + 5161841685*k + 410361107', '2497294800*k**2 + 794129490*k + 63132478'] -/
theorem cls_360360_57289 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 57289)*x*y - (360360*(m:ℤ) + 57289)*x*z - (360360*(m:ℤ) + 57289)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 14326), (16232416200*(m:ℤ)^2 + 5161841685*(m:ℤ) + 410361107), (2497294800*(m:ℤ)^2 + 794129490*(m:ℤ) + 63132478), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 328729, k = m + 0. Witnesses: ['90090*k + 82186', '16232416200*k**2 + 29615871285*k + 13508460797', '2497294800*k**2 + 4556287890*k + 2078224738'] -/
theorem cls_360360_328729 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 328729)*x*y - (360360*(m:ℤ) + 328729)*x*z - (360360*(m:ℤ) + 328729)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 82186), (16232416200*(m:ℤ)^2 + 29615871285*(m:ℤ) + 13508460797), (2497294800*(m:ℤ)^2 + 4556287890*(m:ℤ) + 2078224738), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 236329, k = m + 0. Witnesses: ['2951348400*k**2 + 3871159110*k + 1269408998', '90090*k + 59085', '7370387012308320000*k**4 + 19334851030751256000*k**3 + 19020530930782481100*k**2 + 8316142500153516210*k + 1363491633056514390'] -/
theorem cls_360360_236329 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 236329)*x*y - (360360*(m:ℤ) + 236329)*x*z - (360360*(m:ℤ) + 236329)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 3871159110*(m:ℤ) + 1269408998), (90090*(m:ℤ) + 59085), (7370387012308320000*(m:ℤ)^4 + 19334851030751256000*(m:ℤ)^3 + 19020530930782481100*(m:ℤ)^2 + 8316142500153516210*(m:ℤ) + 1363491633056514390), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 58801, k = m + 0. Witnesses: ['2951348400*k**2 + 963250470*k + 78595556', '90090*k + 14703', '7370387012308320000*k**4 + 4811040779657112000*k**3 + 1177657631922271500*k**2 + 128119886548445610*k + 5226913433130636'] -/
theorem cls_360360_58801 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 58801)*x*y - (360360*(m:ℤ) + 58801)*x*z - (360360*(m:ℤ) + 58801)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 963250470*(m:ℤ) + 78595556), (90090*(m:ℤ) + 14703), (7370387012308320000*(m:ℤ)^4 + 4811040779657112000*(m:ℤ)^3 + 1177657631922271500*(m:ℤ)^2 + 128119886548445610*(m:ℤ) + 5226913433130636), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 208609, k = m + 0. Witnesses: ['90090*k + 52156', '2497294800*k**2 + 2891424690*k + 836939308', '16232416200*k**2 + 18794260485*k + 5440105502'] -/
theorem cls_360360_208609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 208609)*x*y - (360360*(m:ℤ) + 208609)*x*z - (360360*(m:ℤ) + 208609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 52156), (2497294800*(m:ℤ)^2 + 2891424690*(m:ℤ) + 836939308), (16232416200*(m:ℤ)^2 + 18794260485*(m:ℤ) + 5440105502), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 55609, k = m + 0. Witnesses: ['6492966480*k**2 + 2004484482*k + 154704238', '90090*k + 13910', '1248647400*k**2 + 385477785*k + 29750815'] -/
theorem cls_360360_55609 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 55609)*x*y - (360360*(m:ℤ) + 55609)*x*z - (360360*(m:ℤ) + 55609)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(6492966480*(m:ℤ)^2 + 2004484482*(m:ℤ) + 154704238), (90090*(m:ℤ) + 13910), (1248647400*(m:ℤ)^2 + 385477785*(m:ℤ) + 29750815), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 207001, k = m + 0. Witnesses: ['2951348400*k**2 + 3390766470*k + 973902072', '90090*k + 51753', '2456795670769440000*k**4 + 5645162315696904000*k**3 + 4864241147762096100*k**2 + 1862821504240637850*k + 267521478623657544'] -/
theorem cls_360360_207001 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 207001)*x*y - (360360*(m:ℤ) + 207001)*x*z - (360360*(m:ℤ) + 207001)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2951348400*(m:ℤ)^2 + 3390766470*(m:ℤ) + 973902072), (90090*(m:ℤ) + 51753), (2456795670769440000*(m:ℤ)^4 + 5645162315696904000*(m:ℤ)^3 + 4864241147762096100*(m:ℤ)^2 + 1862821504240637850*(m:ℤ) + 267521478623657544), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 133729, k = m + 0. Witnesses: ['16232416200*k**2 + 12048321285*k + 2235681422', '90090*k + 33436', '2497294800*k**2 + 1853587890*k + 343950988'] -/
theorem cls_360360_133729 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 133729)*x*y - (360360*(m:ℤ) + 133729)*x*z - (360360*(m:ℤ) + 133729)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 12048321285*(m:ℤ) + 2235681422), (90090*(m:ℤ) + 33436), (2497294800*(m:ℤ)^2 + 1853587890*(m:ℤ) + 343950988), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 282241, k = m + 0. Witnesses: ['16232416200*k**2 + 25427767365*k + 9958026962', '2497294800*k**2 + 3911964210*k + 1532004148', '90090*k + 70564'] -/
theorem cls_360360_282241 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 282241)*x*y - (360360*(m:ℤ) + 282241)*x*z - (360360*(m:ℤ) + 282241)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 25427767365*(m:ℤ) + 9958026962), (2497294800*(m:ℤ)^2 + 3911964210*(m:ℤ) + 1532004148), (90090*(m:ℤ) + 70564), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 69049, k = m + 0. Witnesses: ['90090*k + 17264', '4637833200*k**2 + 1777411350*k + 170294566', '5791018366813680000*k**4 + 4438720121815980000*k**3 + 1275827181416137350*k**2 + 162983418311978550*k + 7807756539855376'] -/
theorem cls_360360_69049 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 69049)*x*y - (360360*(m:ℤ) + 69049)*x*z - (360360*(m:ℤ) + 69049)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 17264), (4637833200*(m:ℤ)^2 + 1777411350*(m:ℤ) + 170294566), (5791018366813680000*(m:ℤ)^4 + 4438720121815980000*(m:ℤ)^3 + 1275827181416137350*(m:ℤ)^2 + 162983418311978550*(m:ℤ) + 7807756539855376), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 103681, k = m + 0. Witnesses: ['4994589600*k**2 + 2874134340*k + 413479828', '64929664800*k**2 + 37363746420*k + 5375237764', '90090*k + 25922'] -/
theorem cls_360360_103681 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 103681)*x*y - (360360*(m:ℤ) + 103681)*x*z - (360360*(m:ℤ) + 103681)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4994589600*(m:ℤ)^2 + 2874134340*(m:ℤ) + 413479828), (64929664800*(m:ℤ)^2 + 37363746420*(m:ℤ) + 5375237764), (90090*(m:ℤ) + 25922), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 308449, k = m + 0. Witnesses: ['2497294800*k**2 + 4275207090*k + 1829719468', '16232416200*k**2 + 27788846085*k + 11893176542', '90090*k + 77116'] -/
theorem cls_360360_308449 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 308449)*x*y - (360360*(m:ℤ) + 308449)*x*z - (360360*(m:ℤ) + 308449)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2497294800*(m:ℤ)^2 + 4275207090*(m:ℤ) + 1829719468), (16232416200*(m:ℤ)^2 + 27788846085*(m:ℤ) + 11893176542), (90090*(m:ℤ) + 77116), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 282769, k = m + 0. Witnesses: ['4994589600*k**2 + 7838453700*k + 3075395644', '64929664800*k**2 + 101899898100*k + 39980143372', '90090*k + 70694'] -/
theorem cls_360360_282769 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 282769)*x*y - (360360*(m:ℤ) + 282769)*x*z - (360360*(m:ℤ) + 282769)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(4994589600*(m:ℤ)^2 + 7838453700*(m:ℤ) + 3075395644), (64929664800*(m:ℤ)^2 + 101899898100*(m:ℤ) + 39980143372), (90090*(m:ℤ) + 70694), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 145489, k = m + 0. Witnesses: ['90090*k + 36374', '64929664800*k**2 + 52429677300*k + 10584033772', '4994589600*k**2 + 4033052100*k + 814156444'] -/
theorem cls_360360_145489 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 145489)*x*y - (360360*(m:ℤ) + 145489)*x*z - (360360*(m:ℤ) + 145489)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 36374), (64929664800*(m:ℤ)^2 + 52429677300*(m:ℤ) + 10584033772), (4994589600*(m:ℤ)^2 + 4033052100*(m:ℤ) + 814156444), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 271009, k = m + 0. Witnesses: ['90090*k + 67756', '16232416200*k**2 + 24415876485*k + 9181242902', '2497294800*k**2 + 3756288690*k + 1412498908'] -/
theorem cls_360360_271009 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 271009)*x*y - (360360*(m:ℤ) + 271009)*x*z - (360360*(m:ℤ) + 271009)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 67756), (16232416200*(m:ℤ)^2 + 24415876485*(m:ℤ) + 9181242902), (2497294800*(m:ℤ)^2 + 3756288690*(m:ℤ) + 1412498908), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 55729, k = m + 0. Witnesses: ['90090*k + 13936', '16232416200*k**2 + 5021301285*k + 388319672', '2497294800*k**2 + 772507890*k + 59741488'] -/
theorem cls_360360_55729 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 55729)*x*y - (360360*(m:ℤ) + 55729)*x*z - (360360*(m:ℤ) + 55729)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 13936), (16232416200*(m:ℤ)^2 + 5021301285*(m:ℤ) + 388319672), (2497294800*(m:ℤ)^2 + 772507890*(m:ℤ) + 59741488), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 41281, k = m + 0. Witnesses: ['90090*k + 10322', '4994589600*k**2 + 1144406340*k + 65554228', '64929664800*k**2 + 14877282420*k + 852204964'] -/
theorem cls_360360_41281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 41281)*x*y - (360360*(m:ℤ) + 41281)*x*z - (360360*(m:ℤ) + 41281)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(90090*(m:ℤ) + 10322), (4994589600*(m:ℤ)^2 + 1144406340*(m:ℤ) + 65554228), (64929664800*(m:ℤ)^2 + 14877282420*(m:ℤ) + 852204964), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 216409, k = m + 0. Witnesses: ['16232416200*k**2 + 19496962485*k + 5854512677', '90090*k + 54106', '2497294800*k**2 + 2999532690*k + 900694258'] -/
theorem cls_360360_216409 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 216409)*x*y - (360360*(m:ℤ) + 216409)*x*z - (360360*(m:ℤ) + 216409)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 19496962485*(m:ℤ) + 5854512677), (90090*(m:ℤ) + 54106), (2497294800*(m:ℤ)^2 + 2999532690*(m:ℤ) + 900694258), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 205489, k = m + 0. Witnesses: ['16232416200*k**2 + 18513179685*k + 5278601432', '90090*k + 51376', '2497294800*k**2 + 2848181490*k + 812092528'] -/
theorem cls_360360_205489 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 205489)*x*y - (360360*(m:ℤ) + 205489)*x*z - (360360*(m:ℤ) + 205489)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 18513179685*(m:ℤ) + 5278601432), (90090*(m:ℤ) + 51376), (2497294800*(m:ℤ)^2 + 2848181490*(m:ℤ) + 812092528), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 154009, k = m + 0. Witnesses: ['16232416200*k**2 + 13875346485*k + 2965135277', '90090*k + 38506', '2497294800*k**2 + 2134668690*k + 456174658'] -/
theorem cls_360360_154009 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 154009)*x*y - (360360*(m:ℤ) + 154009)*x*z - (360360*(m:ℤ) + 154009)*y*z + 4*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(16232416200*(m:ℤ)^2 + 13875346485*(m:ℤ) + 2965135277), (90090*(m:ℤ) + 38506), (2497294800*(m:ℤ)^2 + 2134668690*(m:ℤ) + 456174658), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring
