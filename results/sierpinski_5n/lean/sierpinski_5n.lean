import Mathlib

/-! AXIOM swarm export for `sierpinski_5n`.
    Statement: forall n >= 2: exists x >= 1: exists y >= 1: exists z >= 1: 5/n = 1/x + 1/y + 1/z
    Class lemmas only (denominator-cleared form). The reduction step is not
    formalized in Lean yet. -/

set_option maxHeartbeats 400000

/-- class n = 5k + 2, k = m + 0. Witnesses: ['10*k**2 + 9*k + 2', '2*k + 1', '2*k + 1'] -/
theorem cls_5_2 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(5*(m:ℤ) + 2)*x*y - (5*(m:ℤ) + 2)*x*z - (5*(m:ℤ) + 2)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(10*(m:ℤ)^2 + 9*(m:ℤ) + 2), (2*(m:ℤ) + 1), (2*(m:ℤ) + 1), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 5k + 4, k = m + 0. Witnesses: ['k + 1', '5*k**2 + 9*k + 5', '25*k**4 + 90*k**3 + 126*k**2 + 81*k + 20'] -/
theorem cls_5_4 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(5*(m:ℤ) + 4)*x*y - (5*(m:ℤ) + 4)*x*z - (5*(m:ℤ) + 4)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨((m:ℤ) + 1), (5*(m:ℤ)^2 + 9*(m:ℤ) + 5), (25*(m:ℤ)^4 + 90*(m:ℤ)^3 + 126*(m:ℤ)^2 + 81*(m:ℤ) + 20), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 5k + 3, k = m + 0. Witnesses: ['5*k**2 + 8*k + 3', '5*k**2 + 8*k + 3', 'k + 1'] -/
theorem cls_5_3 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(5*(m:ℤ) + 3)*x*y - (5*(m:ℤ) + 3)*x*z - (5*(m:ℤ) + 3)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5*(m:ℤ)^2 + 8*(m:ℤ) + 3), (5*(m:ℤ)^2 + 8*(m:ℤ) + 3), ((m:ℤ) + 1), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 60k + 11, k = m + 0. Witnesses: ['60*k + 11', '15*k + 3', '900*k**2 + 345*k + 33'] -/
theorem cls_60_11 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(60*(m:ℤ) + 11)*x*y - (60*(m:ℤ) + 11)*x*z - (60*(m:ℤ) + 11)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(60*(m:ℤ) + 11), (15*(m:ℤ) + 3), (900*(m:ℤ)^2 + 345*(m:ℤ) + 33), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 60k + 31, k = m + 0. Witnesses: ['60*k + 31', '15*k + 8', '900*k**2 + 945*k + 248'] -/
theorem cls_60_31 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(60*(m:ℤ) + 31)*x*y - (60*(m:ℤ) + 31)*x*z - (60*(m:ℤ) + 31)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(60*(m:ℤ) + 31), (15*(m:ℤ) + 8), (900*(m:ℤ)^2 + 945*(m:ℤ) + 248), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 10k + 7, k = m + 0. Witnesses: ['2*k + 2', '20*k**2 + 34*k + 14', '10*k**2 + 17*k + 7'] -/
theorem cls_10_7 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(10*(m:ℤ) + 7)*x*y - (10*(m:ℤ) + 7)*x*z - (10*(m:ℤ) + 7)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2*(m:ℤ) + 2), (20*(m:ℤ)^2 + 34*(m:ℤ) + 14), (10*(m:ℤ)^2 + 17*(m:ℤ) + 7), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 30k + 11, k = m + 0. Witnesses: ['180*k**2 + 156*k + 33', '6*k + 3', '60*k**2 + 52*k + 11'] -/
theorem cls_30_11 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(30*(m:ℤ) + 11)*x*y - (30*(m:ℤ) + 11)*x*z - (30*(m:ℤ) + 11)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(180*(m:ℤ)^2 + 156*(m:ℤ) + 33), (6*(m:ℤ) + 3), (60*(m:ℤ)^2 + 52*(m:ℤ) + 11), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 5k + 0, k = m + 1. Witnesses: ['2*k + 1', '2*k', '4*k**2 + 2*k'] -/
theorem cls_5_0 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(5*(m:ℤ) + 5)*x*y - (5*(m:ℤ) + 5)*x*z - (5*(m:ℤ) + 5)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2*(m:ℤ) + 3), (2*(m:ℤ) + 2), (4*(m:ℤ)^2 + 10*(m:ℤ) + 6), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 10k + 2, k = m + 0. Witnesses: ['10*k + 2', '5*k + 1', '5*k + 1'] -/
theorem cls_10_2 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(10*(m:ℤ) + 2)*x*y - (10*(m:ℤ) + 2)*x*z - (10*(m:ℤ) + 2)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(10*(m:ℤ) + 2), (5*(m:ℤ) + 1), (5*(m:ℤ) + 1), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 241, k = m + 0. Witnesses: ['84*k + 49', '44452800*k**4 + 102876480*k**3 + 89288892*k**2 + 34445250*k + 4983398', '8820*k**2 + 10206*k + 2954'] -/
theorem cls_420_241 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 241)*x*y - (420*(m:ℤ) + 241)*x*z - (420*(m:ℤ) + 241)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(84*(m:ℤ) + 49), (44452800*(m:ℤ)^4 + 102876480*(m:ℤ)^3 + 89288892*(m:ℤ)^2 + 34445250*(m:ℤ) + 4983398), (8820*(m:ℤ)^2 + 10206*(m:ℤ) + 2954), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 61, k = m + 0. Witnesses: ['84*k + 14', '5040*k**2 + 1572*k + 122', '17640*k**2 + 5502*k + 427'] -/
theorem cls_420_61 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 61)*x*y - (420*(m:ℤ) + 61)*x*z - (420*(m:ℤ) + 61)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(84*(m:ℤ) + 14), (5040*(m:ℤ)^2 + 1572*(m:ℤ) + 122), (17640*(m:ℤ)^2 + 5502*(m:ℤ) + 427), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 121, k = m + 0. Witnesses: ['168*k + 27', '10080*k**2 + 3072*k + 234', '158054400*k**4 + 96337920*k**3 + 22008224*k**2 + 2233344*k + 84942'] -/
theorem cls_840_121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 121)*x*y - (840*(m:ℤ) + 121)*x*z - (840*(m:ℤ) + 121)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(168*(m:ℤ) + 27), (10080*(m:ℤ)^2 + 3072*(m:ℤ) + 234), (158054400*(m:ℤ)^4 + 96337920*(m:ℤ)^3 + 22008224*(m:ℤ)^2 + 2233344*(m:ℤ) + 84942), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 361, k = m + 0. Witnesses: ['168*k + 75', '10080*k**2 + 8832*k + 1934', '1422489600*k**4 + 2492743680*k**3 + 1637901216*k**2 + 478261632*k + 52363050'] -/
theorem cls_840_361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 361)*x*y - (840*(m:ℤ) + 361)*x*z - (840*(m:ℤ) + 361)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(168*(m:ℤ) + 75), (10080*(m:ℤ)^2 + 8832*(m:ℤ) + 1934), (1422489600*(m:ℤ)^4 + 2492743680*(m:ℤ)^3 + 1637901216*(m:ℤ)^2 + 478261632*(m:ℤ) + 52363050), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 541, k = m + 0. Witnesses: ['168*k + 111', '10080*k**2 + 13152*k + 4290', '158054400*k**4 + 412446720*k**3 + 403596704*k**2 + 175522208*k + 28624310'] -/
theorem cls_840_541 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 541)*x*y - (840*(m:ℤ) + 541)*x*z - (840*(m:ℤ) + 541)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(168*(m:ℤ) + 111), (10080*(m:ℤ)^2 + 13152*(m:ℤ) + 4290), (158054400*(m:ℤ)^4 + 412446720*(m:ℤ)^3 + 403596704*(m:ℤ)^2 + 175522208*(m:ℤ) + 28624310), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 840k + 781, k = m + 0. Witnesses: ['168*k + 159', '10080*k**2 + 18912*k + 8870', '1422489600*k**4 + 5337722880*k**3 + 7510751136*k**2 + 4696965408*k + 1101467730'] -/
theorem cls_840_781 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(840*(m:ℤ) + 781)*x*y - (840*(m:ℤ) + 781)*x*z - (840*(m:ℤ) + 781)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(168*(m:ℤ) + 159), (10080*(m:ℤ)^2 + 18912*(m:ℤ) + 8870), (1422489600*(m:ℤ)^4 + 5337722880*(m:ℤ)^3 + 7510751136*(m:ℤ)^2 + 4696965408*(m:ℤ) + 1101467730), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 2101, k = m + 0. Witnesses: ['141120*k**2 + 235816*k + 98514', '504*k + 422', '44808422400*k**4 + 149752592640*k**3 + 187680857616*k**2 + 104540062592*k + 21836169927'] -/
theorem cls_2520_2101 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 2101)*x*y - (2520*(m:ℤ) + 2101)*x*z - (2520*(m:ℤ) + 2101)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 235816*(m:ℤ) + 98514), (504*(m:ℤ) + 422), (44808422400*(m:ℤ)^4 + 149752592640*(m:ℤ)^3 + 187680857616*(m:ℤ)^2 + 104540062592*(m:ℤ) + 21836169927), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 1681, k = m + 0. Witnesses: ['141120*k**2 + 188776*k + 63131', '504*k + 338', '179233689600*k**4 + 479521244160*k**3 + 481090103424*k**2 + 214516929032*k + 35869645318'] -/
theorem cls_2520_1681 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 1681)*x*y - (2520*(m:ℤ) + 1681)*x*z - (2520*(m:ℤ) + 1681)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 188776*(m:ℤ) + 63131), (504*(m:ℤ) + 338), (179233689600*(m:ℤ)^4 + 479521244160*(m:ℤ)^3 + 481090103424*(m:ℤ)^2 + 214516929032*(m:ℤ) + 35869645318), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 421, k = m + 0. Witnesses: ['141120*k**2 + 47656*k + 4023', '504*k + 86', '179233689600*k**4 + 121053864960*k**3 + 30658771584*k**2 + 3450913928*k + 145656738'] -/
theorem cls_2520_421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 421)*x*y - (2520*(m:ℤ) + 421)*x*z - (2520*(m:ℤ) + 421)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 47656*(m:ℤ) + 4023), (504*(m:ℤ) + 86), (179233689600*(m:ℤ)^4 + 121053864960*(m:ℤ)^3 + 30658771584*(m:ℤ)^2 + 3450913928*(m:ℤ) + 145656738), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 2281, k = m + 0. Witnesses: ['141120*k**2 + 255976*k + 116078', '504*k + 458', '44808422400*k**4 + 162554999040*k**3 + 221142385296*k**2 + 133709063600*k + 30316613611'] -/
theorem cls_2520_2281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 2281)*x*y - (2520*(m:ℤ) + 2281)*x*z - (2520*(m:ℤ) + 2281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 255976*(m:ℤ) + 116078), (504*(m:ℤ) + 458), (44808422400*(m:ℤ)^4 + 162554999040*(m:ℤ)^3 + 221142385296*(m:ℤ)^2 + 133709063600*(m:ℤ) + 30316613611), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 841, k = m + 0. Witnesses: ['141120*k**2 + 94696*k + 15886', '504*k + 170', '44808422400*k**4 + 60135747840*k**3 + 30264602256*k**2 + 6769438256*k + 567805355'] -/
theorem cls_2520_841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 841)*x*y - (2520*(m:ℤ) + 841)*x*z - (2520*(m:ℤ) + 841)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 94696*(m:ℤ) + 15886), (504*(m:ℤ) + 170), (44808422400*(m:ℤ)^4 + 60135747840*(m:ℤ)^3 + 30264602256*(m:ℤ)^2 + 6769438256*(m:ℤ) + 567805355), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 601, k = m + 0. Witnesses: ['141120*k**2 + 67816*k + 8147', '504*k + 122', '179233689600*k**4 + 172263490560*k**3 + 62085631104*k**2 + 9944877320*k + 597354334'] -/
theorem cls_2520_601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 601)*x*y - (2520*(m:ℤ) + 601)*x*z - (2520*(m:ℤ) + 601)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 67816*(m:ℤ) + 8147), (504*(m:ℤ) + 122), (179233689600*(m:ℤ)^4 + 172263490560*(m:ℤ)^3 + 62085631104*(m:ℤ)^2 + 9944877320*(m:ℤ) + 597354334), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 1021, k = m + 0. Witnesses: ['141120*k**2 + 114856*k + 23370', '504*k + 206', '44808422400*k**4 + 72938154240*k**3 + 44522520336*k**2 + 12078716384*k + 1228829655'] -/
theorem cls_2520_1021 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 1021)*x*y - (2520*(m:ℤ) + 1021)*x*z - (2520*(m:ℤ) + 1021)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 114856*(m:ℤ) + 23370), (504*(m:ℤ) + 206), (44808422400*(m:ℤ)^4 + 72938154240*(m:ℤ)^3 + 44522520336*(m:ℤ)^2 + 12078716384*(m:ℤ) + 1228829655), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 2520k + 1861, k = m + 0. Witnesses: ['141120*k**2 + 208936*k + 77335', '504*k + 374', '179233689600*k**4 + 530730869760*k**3 + 589331401344*k**2 + 290844971144*k + 53826242690'] -/
theorem cls_2520_1861 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(2520*(m:ℤ) + 1861)*x*y - (2520*(m:ℤ) + 1861)*x*z - (2520*(m:ℤ) + 1861)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(141120*(m:ℤ)^2 + 208936*(m:ℤ) + 77335), (504*(m:ℤ) + 374), (179233689600*(m:ℤ)^4 + 530730869760*(m:ℤ)^3 + 589331401344*(m:ℤ)^2 + 290844971144*(m:ℤ) + 53826242690), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 420k + 181, k = m + 0. Witnesses: ['1260*k + 543', '37800*k**2 + 32670*k + 7059', '90*k + 39'] -/
theorem cls_420_181 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(420*(m:ℤ) + 181)*x*y - (420*(m:ℤ) + 181)*x*z - (420*(m:ℤ) + 181)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1260*(m:ℤ) + 543), (37800*(m:ℤ)^2 + 32670*(m:ℤ) + 7059), (90*(m:ℤ) + 39), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 18901, k = m + 0. Witnesses: ['5544*k + 3784', '19209960*k**2 + 26209953*k + 8940173', '13970880*k**2 + 19061784*k + 6501944'] -/
theorem cls_27720_18901 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 18901)*x*y - (27720*(m:ℤ) + 18901)*x*z - (27720*(m:ℤ) + 18901)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5544*(m:ℤ) + 3784), (19209960*(m:ℤ)^2 + 26209953*(m:ℤ) + 8940173), (13970880*(m:ℤ)^2 + 19061784*(m:ℤ) + 6501944), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 1261, k = m + 0. Witnesses: ['5544*k + 253', '38419920*k**2 + 3501036*k + 79761', '536760091929600*k**4 + 97825107663360*k**3 + 6685807235184*k**2 + 203084595252*k + 2313308283'] -/
theorem cls_27720_1261 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 1261)*x*y - (27720*(m:ℤ) + 1261)*x*z - (27720*(m:ℤ) + 1261)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5544*(m:ℤ) + 253), (38419920*(m:ℤ)^2 + 3501036*(m:ℤ) + 79761), (536760091929600*(m:ℤ)^4 + 97825107663360*(m:ℤ)^3 + 6685807235184*(m:ℤ)^2 + 203084595252*(m:ℤ) + 2313308283), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 3781, k = m + 0. Witnesses: ['5544*k + 759', '51226560*k**2 + 14000448*k + 956593', '13970880*k**2 + 3818304*k + 260889'] -/
theorem cls_27720_3781 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 3781)*x*y - (27720*(m:ℤ) + 3781)*x*z - (27720*(m:ℤ) + 3781)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5544*(m:ℤ) + 759), (51226560*(m:ℤ)^2 + 14000448*(m:ℤ) + 956593), (13970880*(m:ℤ)^2 + 3818304*(m:ℤ) + 260889), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 15121, k = m + 0. Witnesses: ['5544*k + 3025', '38419920*k**2 + 41920956*k + 11435259', '536760091929600*k**4 + 1171345291522560*k**3 + 958563606624624*k**2 + 348637768542756*k + 47550951618225'] -/
theorem cls_27720_15121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 15121)*x*y - (27720*(m:ℤ) + 15121)*x*z - (27720*(m:ℤ) + 15121)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5544*(m:ℤ) + 3025), (38419920*(m:ℤ)^2 + 41920956*(m:ℤ) + 11435259), (536760091929600*(m:ℤ)^4 + 1171345291522560*(m:ℤ)^3 + 958563606624624*(m:ℤ)^2 + 348637768542756*(m:ℤ) + 47550951618225), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 27720k + 17641, k = m + 0. Witnesses: ['5544*k + 3531', '51226560*k**2 + 65227008*k + 20763457', '13970880*k**2 + 17789184*k + 5662761'] -/
theorem cls_27720_17641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(27720*(m:ℤ) + 17641)*x*y - (27720*(m:ℤ) + 17641)*x*z - (27720*(m:ℤ) + 17641)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(5544*(m:ℤ) + 3531), (51226560*(m:ℤ)^2 + 65227008*(m:ℤ) + 20763457), (13970880*(m:ℤ)^2 + 17789184*(m:ℤ) + 5662761), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 35281, k = m + 0. Witnesses: ['72072*k + 7059', '25971865920*k**2 + 5086553472*k + 249048579', '1997835840*k**2 + 391273344*k + 19157583'] -/
theorem cls_360360_35281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 35281)*x*y - (360360*(m:ℤ) + 35281)*x*z - (360360*(m:ℤ) + 35281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 7059), (25971865920*(m:ℤ)^2 + 5086553472*(m:ℤ) + 249048579), (1997835840*(m:ℤ)^2 + 391273344*(m:ℤ) + 19157583), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 51661, k = m + 0. Witnesses: ['72072*k + 10335', '25971865920*k**2 + 7447632192*k + 533916435', '1997835840*k**2 + 572894784*k + 41070495'] -/
theorem cls_360360_51661 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 51661)*x*y - (360360*(m:ℤ) + 51661)*x*z - (360360*(m:ℤ) + 51661)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 10335), (25971865920*(m:ℤ)^2 + 7447632192*(m:ℤ) + 533916435), (1997835840*(m:ℤ)^2 + 572894784*(m:ℤ) + 41070495), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 117181, k = m + 0. Witnesses: ['72072*k + 23439', '25971865920*k**2 + 16891947072*k + 2746605459', '1997835840*k**2 + 1299380544*k + 211277343'] -/
theorem cls_360360_117181 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 117181)*x*y - (360360*(m:ℤ) + 117181)*x*z - (360360*(m:ℤ) + 117181)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 23439), (25971865920*(m:ℤ)^2 + 16891947072*(m:ℤ) + 2746605459), (1997835840*(m:ℤ)^2 + 1299380544*(m:ℤ) + 211277343), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 133561, k = m + 0. Witnesses: ['72072*k + 26715', '25971865920*k**2 + 19253025792*k + 3568082115', '1997835840*k**2 + 1481001984*k + 274467855'] -/
theorem cls_360360_133561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 133561)*x*y - (360360*(m:ℤ) + 133561)*x*z - (360360*(m:ℤ) + 133561)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 26715), (25971865920*(m:ℤ)^2 + 19253025792*(m:ℤ) + 3568082115), (1997835840*(m:ℤ)^2 + 1481001984*(m:ℤ) + 274467855), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 166321, k = m + 0. Witnesses: ['72072*k + 33267', '25971865920*k**2 + 23975183232*k + 5533000707', '1997835840*k**2 + 1844244864*k + 425615439'] -/
theorem cls_360360_166321 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 166321)*x*y - (360360*(m:ℤ) + 166321)*x*z - (360360*(m:ℤ) + 166321)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 33267), (25971865920*(m:ℤ)^2 + 23975183232*(m:ℤ) + 5533000707), (1997835840*(m:ℤ)^2 + 1844244864*(m:ℤ) + 425615439), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 231841, k = m + 0. Witnesses: ['72072*k + 46371', '25971865920*k**2 + 33419498112*k + 10750699011', '1997835840*k**2 + 2570730624*k + 826976847'] -/
theorem cls_360360_231841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 231841)*x*y - (360360*(m:ℤ) + 231841)*x*z - (360360*(m:ℤ) + 231841)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 46371), (25971865920*(m:ℤ)^2 + 33419498112*(m:ℤ) + 10750699011), (1997835840*(m:ℤ)^2 + 2570730624*(m:ℤ) + 826976847), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 248221, k = m + 0. Witnesses: ['72072*k + 49647', '25971865920*k**2 + 35780576832*k + 12323427987', '1997835840*k**2 + 2752352064*k + 947955999'] -/
theorem cls_360360_248221 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 248221)*x*y - (360360*(m:ℤ) + 248221)*x*z - (360360*(m:ℤ) + 248221)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 49647), (25971865920*(m:ℤ)^2 + 35780576832*(m:ℤ) + 12323427987), (1997835840*(m:ℤ)^2 + 2752352064*(m:ℤ) + 947955999), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 297361, k = m + 0. Witnesses: ['72072*k + 59475', '25971865920*k**2 + 42863812992*k + 17685545475', '1997835840*k**2 + 3297216384*k + 1360426575'] -/
theorem cls_360360_297361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 297361)*x*y - (360360*(m:ℤ) + 297361)*x*z - (360360*(m:ℤ) + 297361)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 59475), (25971865920*(m:ℤ)^2 + 42863812992*(m:ℤ) + 17685545475), (1997835840*(m:ℤ)^2 + 3297216384*(m:ℤ) + 1360426575), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 2521, k = m + 0. Witnesses: ['72072*k + 507', '25971865920*k**2 + 364396032*k + 1278147', '1997835840*k**2 + 28030464*k + 98319'] -/
theorem cls_360360_2521 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 2521)*x*y - (360360*(m:ℤ) + 2521)*x*z - (360360*(m:ℤ) + 2521)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 507), (25971865920*(m:ℤ)^2 + 364396032*(m:ℤ) + 1278147), (1997835840*(m:ℤ)^2 + 28030464*(m:ℤ) + 98319), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 68041, k = m + 0. Witnesses: ['72072*k + 13611', '25971865920*k**2 + 9808710912*k + 926106051', '1997835840*k**2 + 754516224*k + 71238927'] -/
theorem cls_360360_68041 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 68041)*x*y - (360360*(m:ℤ) + 68041)*x*z - (360360*(m:ℤ) + 68041)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 13611), (25971865920*(m:ℤ)^2 + 9808710912*(m:ℤ) + 926106051), (1997835840*(m:ℤ)^2 + 754516224*(m:ℤ) + 71238927), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 182701, k = m + 0. Witnesses: ['72072*k + 36543', '25971865920*k**2 + 26336261952*k + 6676442643', '1997835840*k**2 + 2025866304*k + 513572511'] -/
theorem cls_360360_182701 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 182701)*x*y - (360360*(m:ℤ) + 182701)*x*z - (360360*(m:ℤ) + 182701)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 36543), (25971865920*(m:ℤ)^2 + 26336261952*(m:ℤ) + 6676442643), (1997835840*(m:ℤ)^2 + 2025866304*(m:ℤ) + 513572511), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 199081, k = m + 0. Witnesses: ['72072*k + 39819', '25971865920*k**2 + 28697340672*k + 7927206339', '1997835840*k**2 + 2207487744*k + 609785103'] -/
theorem cls_360360_199081 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 199081)*x*y - (360360*(m:ℤ) + 199081)*x*z - (360360*(m:ℤ) + 199081)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 39819), (25971865920*(m:ℤ)^2 + 28697340672*(m:ℤ) + 7927206339), (1997835840*(m:ℤ)^2 + 2207487744*(m:ℤ) + 609785103), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 215461, k = m + 0. Witnesses: ['72072*k + 43095', '25971865920*k**2 + 31058419392*k + 9285291795', '1997835840*k**2 + 2389109184*k + 714253215'] -/
theorem cls_360360_215461 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 215461)*x*y - (360360*(m:ℤ) + 215461)*x*z - (360360*(m:ℤ) + 215461)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 43095), (25971865920*(m:ℤ)^2 + 31058419392*(m:ℤ) + 9285291795), (1997835840*(m:ℤ)^2 + 2389109184*(m:ℤ) + 714253215), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 313741, k = m + 0. Witnesses: ['72072*k + 62751', '25971865920*k**2 + 45224891712*k + 19687561491', '1997835840*k**2 + 3478837824*k + 1514427807'] -/
theorem cls_360360_313741 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 313741)*x*y - (360360*(m:ℤ) + 313741)*x*z - (360360*(m:ℤ) + 313741)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 62751), (25971865920*(m:ℤ)^2 + 45224891712*(m:ℤ) + 19687561491), (1997835840*(m:ℤ)^2 + 3478837824*(m:ℤ) + 1514427807), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 346501, k = m + 0. Witnesses: ['72072*k + 69303', '25971865920*k**2 + 49947049152*k + 24013558803', '1997835840*k**2 + 3842080704*k + 1847196831'] -/
theorem cls_360360_346501 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 346501)*x*y - (360360*(m:ℤ) + 346501)*x*z - (360360*(m:ℤ) + 346501)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 69303), (25971865920*(m:ℤ)^2 + 49947049152*(m:ℤ) + 24013558803), (1997835840*(m:ℤ)^2 + 3842080704*(m:ℤ) + 1847196831), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 228061, k = m + 0. Witnesses: ['72072*k + 45617', '2361078720*k**2 + 2988668592*k + 945768967', '1997835840*k**2 + 2528873424*k + 800266049'] -/
theorem cls_360360_228061 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 228061)*x*y - (360360*(m:ℤ) + 228061)*x*z - (360360*(m:ℤ) + 228061)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 45617), (2361078720*(m:ℤ)^2 + 2988668592*(m:ℤ) + 945768967), (1997835840*(m:ℤ)^2 + 2528873424*(m:ℤ) + 800266049), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 119701, k = m + 0. Witnesses: ['72072*k + 23946', '8657288640*k**2 + 5752090344*k + 955453382', '998917920*k**2 + 663702732*k + 110244621'] -/
theorem cls_360360_119701 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 119701)*x*y - (360360*(m:ℤ) + 119701)*x*z - (360360*(m:ℤ) + 119701)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 23946), (8657288640*(m:ℤ)^2 + 5752090344*(m:ℤ) + 955453382), (998917920*(m:ℤ)^2 + 663702732*(m:ℤ) + 110244621), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 6713281, k = m + 0. Witnesses: ['1766086882560*k**2 + 1935361091664*k + 530214933380', '15011738501760*k**2 + 16450569279144*k + 4506826933730', '2450448*k + 1342660'] -/
theorem cls_12252240_6713281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 6713281)*x*y - (12252240*(m:ℤ) + 6713281)*x*z - (12252240*(m:ℤ) + 6713281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1766086882560*(m:ℤ)^2 + 1935361091664*(m:ℤ) + 530214933380), (15011738501760*(m:ℤ)^2 + 16450569279144*(m:ℤ) + 4506826933730), (2450448*(m:ℤ) + 1342660), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 12012841, k = m + 0. Witnesses: ['2450448*k + 2402576', '1364703500160*k**2 + 2676080907864*k + 1311898339928', '1766086882560*k**2 + 3463163527824*k + 1697750792848'] -/
theorem cls_12252240_12012841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 12012841)*x*y - (12252240*(m:ℤ) + 12012841)*x*z - (12252240*(m:ℤ) + 12012841)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 2402576), (1364703500160*(m:ℤ)^2 + 2676080907864*(m:ℤ) + 1311898339928), (1766086882560*(m:ℤ)^2 + 3463163527824*(m:ℤ) + 1697750792848), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 1379701, k = m + 0. Witnesses: ['2450448*k + 275944', '1766086882560*k**2 + 397753980624*k + 22395306632', '15011738501760*k**2 + 3380908835304*k + 190360106372'] -/
theorem cls_12252240_1379701 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 1379701)*x*y - (12252240*(m:ℤ) + 1379701)*x*z - (12252240*(m:ℤ) + 1379701)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 275944), (1766086882560*(m:ℤ)^2 + 397753980624*(m:ℤ) + 22395306632), (15011738501760*(m:ℤ)^2 + 3380908835304*(m:ℤ) + 190360106372), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 54181, k = m + 0. Witnesses: ['72072*k + 10842', '998917920*k**2 + 300459852*k + 22593477', '8657288640*k**2 + 2603985384*k + 195810134'] -/
theorem cls_360360_54181 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 54181)*x*y - (360360*(m:ℤ) + 54181)*x*z - (360360*(m:ℤ) + 54181)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 10842), (998917920*(m:ℤ)^2 + 300459852*(m:ℤ) + 22593477), (8657288640*(m:ℤ)^2 + 2603985384*(m:ℤ) + 195810134), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7019461, k = m + 0. Witnesses: ['3335941889280*k**2 + 3822407821232*k + 1094953242352', '2945781605819915941478400*k**4 + 6750704312872584658513920*k**3 + 5801347674988133295291264*k**2 + 2215777678645977679529296*k + 317361865482270306123152', '2450448*k + 1403894'] -/
theorem cls_12252240_7019461 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7019461)*x*y - (12252240*(m:ℤ) + 7019461)*x*z - (12252240*(m:ℤ) + 7019461)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3335941889280*(m:ℤ)^2 + 3822407821232*(m:ℤ) + 1094953242352), (2945781605819915941478400*(m:ℤ)^4 + 6750704312872584658513920*(m:ℤ)^3 + 5801347674988133295291264*(m:ℤ)^2 + 2215777678645977679529296*(m:ℤ) + 317361865482270306123152), (2450448*(m:ℤ) + 1403894), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 152461, k = m + 0. Witnesses: ['8657288640*k**2 + 7326142824*k + 1549918526', '998917920*k**2 + 845324172*k + 178836753', '72072*k + 30498'] -/
theorem cls_360360_152461 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 152461)*x*y - (360360*(m:ℤ) + 152461)*x*z - (360360*(m:ℤ) + 152461)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(8657288640*(m:ℤ)^2 + 7326142824*(m:ℤ) + 1549918526), (998917920*(m:ℤ)^2 + 845324172*(m:ℤ) + 178836753), (72072*(m:ℤ) + 30498), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 4213441, k = m + 0. Witnesses: ['3335941889280*k**2 + 2294406466352*k + 394513844036', '2450448*k + 842690', '2945781605819915941478400*k**4 + 4052121163485109215621120*k**3 + 2090237174805813633984384*k**2 + 479210354903249434056592*k + 41199134065033486006660'] -/
theorem cls_12252240_4213441 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 4213441)*x*y - (12252240*(m:ℤ) + 4213441)*x*z - (12252240*(m:ℤ) + 4213441)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3335941889280*(m:ℤ)^2 + 2294406466352*(m:ℤ) + 394513844036), (2450448*(m:ℤ) + 842690), (2945781605819915941478400*(m:ℤ)^4 + 4052121163485109215621120*(m:ℤ)^3 + 2090237174805813633984384*(m:ℤ)^2 + 479210354903249434056592*(m:ℤ) + 41199134065033486006660), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 8947261, k = m + 0. Witnesses: ['3335941889280*k**2 + 4872179744432*k + 1778967998392', '2450448*k + 1789454', '2945781605819915941478400*k**4 + 8604692736115888397905920*k**3 + 9425436139347300887278464*k**2 + 4588650978220079015701456*k + 837721889813678391744872'] -/
theorem cls_12252240_8947261 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 8947261)*x*y - (12252240*(m:ℤ) + 8947261)*x*z - (12252240*(m:ℤ) + 8947261)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3335941889280*(m:ℤ)^2 + 4872179744432*(m:ℤ) + 1778967998392), (2450448*(m:ℤ) + 1789454), (2945781605819915941478400*(m:ℤ)^4 + 8604692736115888397905920*(m:ℤ)^3 + 9425436139347300887278464*(m:ℤ)^2 + 4588650978220079015701456*(m:ℤ) + 837721889813678391744872), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 299881, k = m + 0. Witnesses: ['998917920*k**2 + 1662620652*k + 691825467', '8657288640*k**2 + 14409378984*k + 5995820714', '72072*k + 59982'] -/
theorem cls_360360_299881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 299881)*x*y - (360360*(m:ℤ) + 299881)*x*z - (360360*(m:ℤ) + 299881)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(998917920*(m:ℤ)^2 + 1662620652*(m:ℤ) + 691825467), (8657288640*(m:ℤ)^2 + 14409378984*(m:ℤ) + 5995820714), (72072*(m:ℤ) + 59982), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 3463741, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 3331125665557157761413120*k**3 + 1412579030531829339763584*k**2 + 266226924514297828633552*k + 18815790250807516401000', '2450448*k + 692750', '3335941889280*k**2 + 1886161829552*k + 266611841976'] -/
theorem cls_12252240_3463741 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 3463741)*x*y - (12252240*(m:ℤ) + 3463741)*x*z - (12252240*(m:ℤ) + 3463741)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 3331125665557157761413120*(m:ℤ)^3 + 1412579030531829339763584*(m:ℤ)^2 + 266226924514297828633552*(m:ℤ) + 18815790250807516401000), (2450448*(m:ℤ) + 692750), (3335941889280*(m:ℤ)^2 + 1886161829552*(m:ℤ) + 266611841976), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 8169841, k = m + 0. Witnesses: ['1766086882560*k**2 + 2355269860944*k + 785252437556', '2450448*k + 1633972', '15011738501760*k**2 + 20019793818024*k + 6674645719226'] -/
theorem cls_12252240_8169841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 8169841)*x*y - (12252240*(m:ℤ) + 8169841)*x*z - (12252240*(m:ℤ) + 8169841)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1766086882560*(m:ℤ)^2 + 2355269860944*(m:ℤ) + 785252437556), (2450448*(m:ℤ) + 1633972), (15011738501760*(m:ℤ)^2 + 20019793818024*(m:ℤ) + 6674645719226), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10832221, k = m + 0. Witnesses: ['3532173765120*k**2 + 6245601249888*k + 2760873159596', '2450448*k + 2166446', '60046954007040*k**2 + 106175221248096*k + 46934843713132'] -/
theorem cls_12252240_10832221 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10832221)*x*y - (12252240*(m:ℤ) + 10832221)*x*z - (12252240*(m:ℤ) + 10832221)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3532173765120*(m:ℤ)^2 + 6245601249888*(m:ℤ) + 2760873159596), (2450448*(m:ℤ) + 2166446), (60046954007040*(m:ℤ)^2 + 106175221248096*(m:ℤ) + 46934843713132), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 3806461, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 3660723607467078426193920*k**3 + 1705943335693685403579264*k**2 + 353329374998219539615696*k + 27442656936064253542952', '3335941889280*k**2 + 2072787949232*k + 321981768952', '2450448*k + 761294'] -/
theorem cls_12252240_3806461 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 3806461)*x*y - (12252240*(m:ℤ) + 3806461)*x*z - (12252240*(m:ℤ) + 3806461)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 3660723607467078426193920*(m:ℤ)^3 + 1705943335693685403579264*(m:ℤ)^2 + 353329374998219539615696*(m:ℤ) + 27442656936064253542952), (3335941889280*(m:ℤ)^2 + 2072787949232*(m:ℤ) + 321981768952), (2450448*(m:ℤ) + 761294), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11318581, k = m + 0. Witnesses: ['1766086882560*k**2 + 3263013818064*k + 1507182245960', '15011738501760*k**2 + 27735617453544*k + 12811049090660', '2450448*k + 2263720'] -/
theorem cls_12252240_11318581 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11318581)*x*y - (12252240*(m:ℤ) + 11318581)*x*z - (12252240*(m:ℤ) + 11318581)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1766086882560*(m:ℤ)^2 + 3263013818064*(m:ℤ) + 1507182245960), (15011738501760*(m:ℤ)^2 + 27735617453544*(m:ℤ) + 12811049090660), (2450448*(m:ℤ) + 2263720), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7469281, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 7183301611629355531038720*k**3 + 6568692406844446435100544*k**2 + 2669630965354976529546640*k + 406869190039945167864356', '3335941889280*k**2 + 4067354603312*k + 1239782797348', '2450448*k + 1493858'] -/
theorem cls_12252240_7469281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7469281)*x*y - (12252240*(m:ℤ) + 7469281)*x*z - (12252240*(m:ℤ) + 7469281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 7183301611629355531038720*(m:ℤ)^3 + 6568692406844446435100544*(m:ℤ)^2 + 2669630965354976529546640*(m:ℤ) + 406869190039945167864356), (3335941889280*(m:ℤ)^2 + 4067354603312*(m:ℤ) + 1239782797348), (2450448*(m:ℤ) + 1493858), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 168841, k = m + 0. Witnesses: ['998917920*k**2 + 936134892*k + 219324459', '8657288640*k**2 + 8113169064*k + 1900811978', '72072*k + 33774'] -/
theorem cls_360360_168841 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 168841)*x*y - (360360*(m:ℤ) + 168841)*x*z - (360360*(m:ℤ) + 168841)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(998917920*(m:ℤ)^2 + 936134892*(m:ℤ) + 219324459), (8657288640*(m:ℤ)^2 + 8113169064*(m:ℤ) + 1900811978), (72072*(m:ℤ) + 33774), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5605741, k = m + 0. Witnesses: ['2450448*k + 1121150', '3335941889280*k**2 + 3052575077552*k + 698319613576', '2945781605819915941478400*k**4 + 5391112802494161916293120*k**3 + 3699879328097734849651584*k**2 + 1128532790415216121887952*k + 129083898362372435432600'] -/
theorem cls_12252240_5605741 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5605741)*x*y - (12252240*(m:ℤ) + 5605741)*x*z - (12252240*(m:ℤ) + 5605741)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1121150), (3335941889280*(m:ℤ)^2 + 3052575077552*(m:ℤ) + 698319613576), (2945781605819915941478400*(m:ℤ)^4 + 5391112802494161916293120*(m:ℤ)^3 + 3699879328097734849651584*(m:ℤ)^2 + 1128532790415216121887952*(m:ℤ) + 129083898362372435432600), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 217981, k = m + 0. Witnesses: ['72072*k + 43602', '8657288640*k**2 + 10474247784*k + 3168135854', '998917920*k**2 + 1208567052*k + 365554137'] -/
theorem cls_360360_217981 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 217981)*x*y - (360360*(m:ℤ) + 217981)*x*z - (360360*(m:ℤ) + 217981)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 43602), (8657288640*(m:ℤ)^2 + 10474247784*(m:ℤ) + 3168135854), (998917920*(m:ℤ)^2 + 1208567052*(m:ℤ) + 365554137), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5627161, k = m + 0. Witnesses: ['3335941889280*k**2 + 3064239210032*k + 703666479212', '2945781605819915941478400*k**4 + 5411712673863531957841920*k**3 + 3728208415885386144776064*k**2 + 1141518926319241564830736*k + 131068194872811282146332', '2450448*k + 1125434'] -/
theorem cls_12252240_5627161 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5627161)*x*y - (12252240*(m:ℤ) + 5627161)*x*z - (12252240*(m:ℤ) + 5627161)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3335941889280*(m:ℤ)^2 + 3064239210032*(m:ℤ) + 703666479212), (2945781605819915941478400*(m:ℤ)^4 + 5411712673863531957841920*(m:ℤ)^3 + 3728208415885386144776064*(m:ℤ)^2 + 1141518926319241564830736*(m:ℤ) + 131068194872811282146332), (2450448*(m:ℤ) + 1125434), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 234361, k = m + 0. Witnesses: ['8657288640*k**2 + 11261274024*k + 3662124986', '998917920*k**2 + 1299377772*k + 422552883', '72072*k + 46878'] -/
theorem cls_360360_234361 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 234361)*x*y - (360360*(m:ℤ) + 234361)*x*z - (360360*(m:ℤ) + 234361)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(8657288640*(m:ℤ)^2 + 11261274024*(m:ℤ) + 3662124986), (998917920*(m:ℤ)^2 + 1299377772*(m:ℤ) + 422552883), (72072*(m:ℤ) + 46878), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11046421, k = m + 0. Witnesses: ['3532173765120*k**2 + 6369103829088*k + 2871141560636', '60046954007040*k**2 + 108274765094496*k + 48809406530812', '2450448*k + 2209286'] -/
theorem cls_12252240_11046421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11046421)*x*y - (12252240*(m:ℤ) + 11046421)*x*z - (12252240*(m:ℤ) + 11046421)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3532173765120*(m:ℤ)^2 + 6369103829088*(m:ℤ) + 2871141560636), (60046954007040*(m:ℤ)^2 + 108274765094496*(m:ℤ) + 48809406530812), (2450448*(m:ℤ) + 2209286), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 21421, k = m + 0. Witnesses: ['72072*k + 4290', '998917920*k**2 + 118838412*k + 3534465', '8657288640*k**2 + 1029932904*k + 30632030'] -/
theorem cls_360360_21421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 21421)*x*y - (360360*(m:ℤ) + 21421)*x*z - (360360*(m:ℤ) + 21421)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 4290), (998917920*(m:ℤ)^2 + 118838412*(m:ℤ) + 3534465), (8657288640*(m:ℤ)^2 + 1029932904*(m:ℤ) + 30632030), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 47881, k = m + 0. Witnesses: ['2361078720*k**2 + 627589872*k + 41704351', '72072*k + 9581', '1997835840*k**2 + 531037584*k + 35288297'] -/
theorem cls_360360_47881 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 47881)*x*y - (360360*(m:ℤ) + 47881)*x*z - (360360*(m:ℤ) + 47881)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2361078720*(m:ℤ)^2 + 627589872*(m:ℤ) + 41704351), (72072*(m:ℤ) + 9581), (1997835840*(m:ℤ)^2 + 531037584*(m:ℤ) + 35288297), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 743401, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 714942001647162484715520*k**3 + 65068732275845061988224*k**2 + 2632033187709296395024*k + 39924698425652599852', '2450448*k + 148682', '3335941889280*k**2 + 404817004592*k + 12281149724'] -/
theorem cls_12252240_743401 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 743401)*x*y - (12252240*(m:ℤ) + 743401)*x*z - (12252240*(m:ℤ) + 743401)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 714942001647162484715520*(m:ℤ)^3 + 65068732275845061988224*(m:ℤ)^2 + 2632033187709296395024*(m:ℤ) + 39924698425652599852), (2450448*(m:ℤ) + 148682), (3335941889280*(m:ℤ)^2 + 404817004592*(m:ℤ) + 12281149724), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 9656641, k = m + 0. Witnesses: ['1364703500160*k**2 + 2151194946264*k + 847737200108', '2450448*k + 1931336', '1766086882560*k**2 + 2783899342224*k + 1097071670728'] -/
theorem cls_12252240_9656641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 9656641)*x*y - (12252240*(m:ℤ) + 9656641)*x*z - (12252240*(m:ℤ) + 9656641)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1364703500160*(m:ℤ)^2 + 2151194946264*(m:ℤ) + 847737200108), (2450448*(m:ℤ) + 1931336), (1766086882560*(m:ℤ)^2 + 2783899342224*(m:ℤ) + 1097071670728), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 8411761, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 8089695951881637359185920*k**3 + 8330961356480330230126464*k**2 + 3813076537858502894835856*k + 654466156189540644941172', '2450448*k + 1682354', '3335941889280*k**2 + 4580576432432*k + 1572395529492'] -/
theorem cls_12252240_8411761 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 8411761)*x*y - (12252240*(m:ℤ) + 8411761)*x*z - (12252240*(m:ℤ) + 8411761)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 8089695951881637359185920*(m:ℤ)^3 + 8330961356480330230126464*(m:ℤ)^2 + 3813076537858502894835856*(m:ℤ) + 654466156189540644941172), (2450448*(m:ℤ) + 1682354), (3335941889280*(m:ℤ)^2 + 4580576432432*(m:ℤ) + 1572395529492), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10483201, k = m + 0. Witnesses: ['15011738501760*k**2 + 25688562203304*k + 10989770238722', '1766086882560*k**2 + 3022183788624*k + 1292914145732', '2450448*k + 2096644'] -/
theorem cls_12252240_10483201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10483201)*x*y - (12252240*(m:ℤ) + 10483201)*x*z - (12252240*(m:ℤ) + 10483201)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 25688562203304*(m:ℤ) + 10989770238722), (1766086882560*(m:ℤ)^2 + 3022183788624*(m:ℤ) + 1292914145732), (2450448*(m:ℤ) + 2096644), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11539081, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 11097277171809663425310720*k**3 + 15677022744746754831183744*k**2 + 9843016778272714548912400*k + 2317523411687957227399756', '3335941889280*k**2 + 6283539774512*k + 2958899870588', '2450448*k + 2307818'] -/
theorem cls_12252240_11539081 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11539081)*x*y - (12252240*(m:ℤ) + 11539081)*x*z - (12252240*(m:ℤ) + 11539081)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 11097277171809663425310720*(m:ℤ)^3 + 15677022744746754831183744*(m:ℤ)^2 + 9843016778272714548912400*(m:ℤ) + 2317523411687957227399756), (3335941889280*(m:ℤ)^2 + 6283539774512*(m:ℤ) + 2958899870588), (2450448*(m:ℤ) + 2307818), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 3328921, k = m + 0. Witnesses: ['2450448*k + 665788', '1766086882560*k**2 + 959690715984*k + 130373862044', '15011738501760*k**2 + 8157371085864*k + 1108177827374'] -/
theorem cls_12252240_3328921 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 3328921)*x*y - (12252240*(m:ℤ) + 3328921)*x*z - (12252240*(m:ℤ) + 3328921)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 665788), (1766086882560*(m:ℤ)^2 + 959690715984*(m:ℤ) + 130373862044), (15011738501760*(m:ℤ)^2 + 8157371085864*(m:ℤ) + 1108177827374), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 332641, k = m + 0. Witnesses: ['72072*k + 66534', '998917920*k**2 + 1844242092*k + 851228319', '8657288640*k**2 + 15983431464*k + 7377312098'] -/
theorem cls_360360_332641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 332641)*x*y - (360360*(m:ℤ) + 332641)*x*z - (360360*(m:ℤ) + 332641)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 66534), (998917920*(m:ℤ)^2 + 1844242092*(m:ℤ) + 851228319), (8657288640*(m:ℤ)^2 + 15983431464*(m:ℤ) + 7377312098), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 3500281, k = m + 0. Witnesses: ['2450448*k + 700060', '1766086882560*k**2 + 1009091747664*k + 144141571580', '15011738501760*k**2 + 8577279855144*k + 1225203358430'] -/
theorem cls_12252240_3500281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 3500281)*x*y - (12252240*(m:ℤ) + 3500281)*x*z - (12252240*(m:ℤ) + 3500281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 700060), (1766086882560*(m:ℤ)^2 + 1009091747664*(m:ℤ) + 144141571580), (15011738501760*(m:ℤ)^2 + 8577279855144*(m:ℤ) + 1225203358430), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10061101, k = m + 0. Witnesses: ['2945781605819915941478400*k**4 + 9675886047323130558443520*k**3 + 11918242337088985290417024*k**2 + 6524558966527480064250064*k + 1339434179040851622096472', '3335941889280*k**2 + 5478714633392*k + 2249463197384', '2450448*k + 2012222'] -/
theorem cls_12252240_10061101 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10061101)*x*y - (12252240*(m:ℤ) + 10061101)*x*z - (12252240*(m:ℤ) + 10061101)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2945781605819915941478400*(m:ℤ)^4 + 9675886047323130558443520*(m:ℤ)^3 + 11918242337088985290417024*(m:ℤ)^2 + 6524558966527480064250064*(m:ℤ) + 1339434179040851622096472), (3335941889280*(m:ℤ)^2 + 5478714633392*(m:ℤ) + 2249463197384), (2450448*(m:ℤ) + 2012222), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11982601, k = m + 0. Witnesses: ['1766086882560*k**2 + 3454442815824*k + 1689211228172', '15011738501760*k**2 + 29362763934504*k + 14358295439462', '2450448*k + 2396524'] -/
theorem cls_12252240_11982601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11982601)*x*y - (12252240*(m:ℤ) + 11982601)*x*z - (12252240*(m:ℤ) + 11982601)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1766086882560*(m:ℤ)^2 + 3454442815824*(m:ℤ) + 1689211228172), (15011738501760*(m:ℤ)^2 + 29362763934504*(m:ℤ) + 14358295439462), (2450448*(m:ℤ) + 2396524), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 265861, k = m + 0. Witnesses: ['15011738501760*k**2 + 651501834984*k + 7068712268', '2450448*k + 53176', '1766086882560*k**2 + 76647274704*k + 831613208'] -/
theorem cls_12252240_265861 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 265861)*x*y - (12252240*(m:ℤ) + 265861)*x*z - (12252240*(m:ℤ) + 265861)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 651501834984*(m:ℤ) + 7068712268), (2450448*(m:ℤ) + 53176), (1766086882560*(m:ℤ)^2 + 76647274704*(m:ℤ) + 831613208), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 844201, k = m + 0. Witnesses: ['15011738501760*k**2 + 2068693931304*k + 71269136822', '2450448*k + 168844', '1766086882560*k**2 + 243375756624*k + 8384604332'] -/
theorem cls_12252240_844201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 844201)*x*y - (12252240*(m:ℤ) + 844201)*x*z - (12252240*(m:ℤ) + 844201)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 2068693931304*(m:ℤ) + 71269136822), (2450448*(m:ℤ) + 168844), (1766086882560*(m:ℤ)^2 + 243375756624*(m:ℤ) + 8384604332), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5920741, k = m + 0. Witnesses: ['15011738501760*k**2 + 14508491221224*k + 3505528648316', '2450448*k + 1184152', '1766086882560*k**2 + 1706881320144*k + 412415135096'] -/
theorem cls_12252240_5920741 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5920741)*x*y - (12252240*(m:ℤ) + 5920741)*x*z - (12252240*(m:ℤ) + 5920741)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 14508491221224*(m:ℤ) + 3505528648316), (2450448*(m:ℤ) + 1184152), (1766086882560*(m:ℤ)^2 + 1706881320144*(m:ℤ) + 412415135096), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5835061, k = m + 0. Witnesses: ['15011738501760*k**2 + 14298536836584*k + 3404804773988', '2450448*k + 1167016', '1766086882560*k**2 + 1682180804304*k + 400565267528'] -/
theorem cls_12252240_5835061 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5835061)*x*y - (12252240*(m:ℤ) + 5835061)*x*z - (12252240*(m:ℤ) + 5835061)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 14298536836584*(m:ℤ) + 3404804773988), (2450448*(m:ℤ) + 1167016), (1766086882560*(m:ℤ)^2 + 1682180804304*(m:ℤ) + 400565267528), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7784281, k = m + 0. Witnesses: ['15011738501760*k**2 + 19074999087144*k + 6059517858830', '2450448*k + 1556860', '1766086882560*k**2 + 2244117539664*k + 712884453980'] -/
theorem cls_12252240_7784281 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7784281)*x*y - (12252240*(m:ℤ) + 7784281)*x*z - (12252240*(m:ℤ) + 7784281)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(15011738501760*(m:ℤ)^2 + 19074999087144*(m:ℤ) + 6059517858830), (2450448*(m:ℤ) + 1556860), (1766086882560*(m:ℤ)^2 + 2244117539664*(m:ℤ) + 712884453980), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 9482761, k = m + 0. Witnesses: ['2450448*k + 1896554', '3532173765120*k**2 + 5467535000928*k + 2115831565364', '60046954007040*k**2 + 92948095015776*k + 35969136611188'] -/
theorem cls_12252240_9482761 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 9482761)*x*y - (12252240*(m:ℤ) + 9482761)*x*z - (12252240*(m:ℤ) + 9482761)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1896554), (3532173765120*(m:ℤ)^2 + 5467535000928*(m:ℤ) + 2115831565364), (60046954007040*(m:ℤ)^2 + 92948095015776*(m:ℤ) + 35969136611188), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11361421, k = m + 0. Witnesses: ['1766086882560*k**2 + 3275364075984*k + 1518612976544', '15011738501760*k**2 + 27840594645864*k + 12908210300624', '2450448*k + 2272288'] -/
theorem cls_12252240_11361421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11361421)*x*y - (12252240*(m:ℤ) + 11361421)*x*z - (12252240*(m:ℤ) + 11361421)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(1766086882560*(m:ℤ)^2 + 3275364075984*(m:ℤ) + 1518612976544), (15011738501760*(m:ℤ)^2 + 27840594645864*(m:ℤ) + 12908210300624), (2450448*(m:ℤ) + 2272288), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 11125801, k = m + 0. Witnesses: ['2450448*k + 2225164', '15011738501760*k**2 + 27263220088104*k + 12378365928182', '1766086882560*k**2 + 3207437657424*k + 1456278344492'] -/
theorem cls_12252240_11125801 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 11125801)*x*y - (12252240*(m:ℤ) + 11125801)*x*z - (12252240*(m:ℤ) + 11125801)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 2225164), (15011738501760*(m:ℤ)^2 + 27263220088104*(m:ℤ) + 12378365928182), (1766086882560*(m:ℤ)^2 + 3207437657424*(m:ℤ) + 1456278344492), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 6583501, k = m + 0. Witnesses: ['2450448*k + 1316707', '883043441280*k**2 + 948974618592*k + 254957113271', '3787433493197034781900800*k**4 + 8140433610920307154698240*k**3 + 6561170594746789565351808*k**2 + 2350350342000363957430176*k + 315729486664655303866871'] -/
theorem cls_12252240_6583501 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 6583501)*x*y - (12252240*(m:ℤ) + 6583501)*x*z - (12252240*(m:ℤ) + 6583501)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1316707), (883043441280*(m:ℤ)^2 + 948974618592*(m:ℤ) + 254957113271), (3787433493197034781900800*(m:ℤ)^4 + 8140433610920307154698240*(m:ℤ)^3 + 6561170594746789565351808*(m:ℤ)^2 + 2350350342000363957430176*(m:ℤ) + 315729486664655303866871), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 207901, k = m + 0. Witnesses: ['2450448*k + 41582', '3335941889280*k**2 + 113213692592*k + 960548824', '2945781605819915941478400*k**4 + 199945217412911445995520*k**3 + 5089238019284271076224*k**2 + 57572088917344425424*k + 244231951674452552'] -/
theorem cls_12252240_207901 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 207901)*x*y - (12252240*(m:ℤ) + 207901)*x*z - (12252240*(m:ℤ) + 207901)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 41582), (3335941889280*(m:ℤ)^2 + 113213692592*(m:ℤ) + 960548824), (2945781605819915941478400*(m:ℤ)^4 + 199945217412911445995520*(m:ℤ)^3 + 5089238019284271076224*(m:ℤ)^2 + 57572088917344425424*(m:ℤ) + 244231951674452552), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 8197561, k = m + 0. Witnesses: ['2450448*k + 1639514', '3335941889280*k**2 + 4463935107632*k + 1493335113932', '2945781605819915941478400*k**4 + 7883697238187936943697920*k**3 + 7912078667929554680225664*k**2 + 3529138787222958807513616*k + 590307290072644746783292'] -/
theorem cls_12252240_8197561 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 8197561)*x*y - (12252240*(m:ℤ) + 8197561)*x*z - (12252240*(m:ℤ) + 8197561)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1639514), (3335941889280*(m:ℤ)^2 + 4463935107632*(m:ℤ) + 1493335113932), (2945781605819915941478400*(m:ℤ)^4 + 7883697238187936943697920*(m:ℤ)^3 + 7912078667929554680225664*(m:ℤ)^2 + 3529138787222958807513616*(m:ℤ) + 590307290072644746783292), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 1236061, k = m + 0. Witnesses: ['3532173765120*k**2 + 712685701728*k + 35949598124', '2450448*k + 247214', '60046954007040*k**2 + 12115656929376*k + 611143168108'] -/
theorem cls_12252240_1236061 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 1236061)*x*y - (12252240*(m:ℤ) + 1236061)*x*z - (12252240*(m:ℤ) + 1236061)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3532173765120*(m:ℤ)^2 + 712685701728*(m:ℤ) + 35949598124), (2450448*(m:ℤ) + 247214), (60046954007040*(m:ℤ)^2 + 12115656929376*(m:ℤ) + 611143168108), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 1728721, k = m + 0. Witnesses: ['2450448*k + 345746', '3335941889280*k**2 + 941367098672*k + 66410930100', '2945781605819915941478400*k**4 + 1662536084638184395960320*k**3 + 351862417509566975915904*k**2 + 33097269487006512515728*k + 1167461903778405954900'] -/
theorem cls_12252240_1728721 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 1728721)*x*y - (12252240*(m:ℤ) + 1728721)*x*z - (12252240*(m:ℤ) + 1728721)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 345746), (3335941889280*(m:ℤ)^2 + 941367098672*(m:ℤ) + 66410930100), (2945781605819915941478400*(m:ℤ)^4 + 1662536084638184395960320*(m:ℤ)^3 + 351862417509566975915904*(m:ℤ)^2 + 33097269487006512515728*(m:ℤ) + 1167461903778405954900), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10761661, k = m + 0. Witnesses: ['2450448*k + 2152336', '15011738501760*k**2 + 26370913953384*k + 11581355195048', '1766086882560*k**2 + 3102460465104*k + 1362512375888'] -/
theorem cls_12252240_10761661 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10761661)*x*y - (12252240*(m:ℤ) + 10761661)*x*z - (12252240*(m:ℤ) + 10761661)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 2152336), (15011738501760*(m:ℤ)^2 + 26370913953384*(m:ℤ) + 11581355195048), (1766086882560*(m:ℤ)^2 + 3102460465104*(m:ℤ) + 1362512375888), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7105141, k = m + 0. Witnesses: ['60046954007040*k**2 + 69643158320736*k + 20193237030460', '3532173765120*k**2 + 4096656371808*k + 1187837472380', '2450448*k + 1421030'] -/
theorem cls_12252240_7105141 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7105141)*x*y - (12252240*(m:ℤ) + 7105141)*x*z - (12252240*(m:ℤ) + 7105141)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(60046954007040*(m:ℤ)^2 + 69643158320736*(m:ℤ) + 20193237030460), (3532173765120*(m:ℤ)^2 + 4096656371808*(m:ℤ) + 1187837472380), (2450448*(m:ℤ) + 1421030), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 78121, k = m + 0. Witnesses: ['72072*k + 15626', '77915597760*k**2 + 33783966216*k + 3662156238', '2996753760*k**2 + 1299383316*k + 140852163'] -/
theorem cls_360360_78121 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 78121)*x*y - (360360*(m:ℤ) + 78121)*x*z - (360360*(m:ℤ) + 78121)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 15626), (77915597760*(m:ℤ)^2 + 33783966216*(m:ℤ) + 3662156238), (2996753760*(m:ℤ)^2 + 1299383316*(m:ℤ) + 140852163), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7313041, k = m + 0. Witnesses: ['2450448*k + 1462612', '15011738501760*k**2 + 17920249971624*k + 5348070761546', '1766086882560*k**2 + 2108264702544*k + 629184795476'] -/
theorem cls_12252240_7313041 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7313041)*x*y - (12252240*(m:ℤ) + 7313041)*x*z - (12252240*(m:ℤ) + 7313041)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1462612), (15011738501760*(m:ℤ)^2 + 17920249971624*(m:ℤ) + 5348070761546), (1766086882560*(m:ℤ)^2 + 2108264702544*(m:ℤ) + 629184795476), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 291061, k = m + 0. Witnesses: ['72072*k + 58214', '77915597760*k**2 + 125866036296*k + 50831475162', '2996753760*k**2 + 4841001396*k + 1955056737'] -/
theorem cls_360360_291061 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 291061)*x*y - (360360*(m:ℤ) + 291061)*x*z - (360360*(m:ℤ) + 291061)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 58214), (77915597760*(m:ℤ)^2 + 125866036296*(m:ℤ) + 50831475162), (2996753760*(m:ℤ)^2 + 4841001396*(m:ℤ) + 1955056737), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5498641, k = m + 0. Witnesses: ['3532173765120*k**2 + 3170387027808*k + 711414172580', '60046954007040*k**2 + 53896579472736*k + 12094040933860', '2450448*k + 1099730'] -/
theorem cls_12252240_5498641 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5498641)*x*y - (12252240*(m:ℤ) + 5498641)*x*z - (12252240*(m:ℤ) + 5498641)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(3532173765120*(m:ℤ)^2 + 3170387027808*(m:ℤ) + 711414172580), (60046954007040*(m:ℤ)^2 + 53896579472736*(m:ℤ) + 12094040933860), (2450448*(m:ℤ) + 1099730), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 5691421, k = m + 0. Witnesses: ['2450448*k + 1138286', '3335941889280*k**2 + 3099231607472*k + 719829427160', '2945781605819915941478400*k**4 + 5473512287971642082488320*k**3 + 3813843926948774751736704*k**2 + 1181074294925407922607568*k + 137158518759557926778440'] -/
theorem cls_12252240_5691421 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 5691421)*x*y - (12252240*(m:ℤ) + 5691421)*x*z - (12252240*(m:ℤ) + 5691421)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1138286), (3335941889280*(m:ℤ)^2 + 3099231607472*(m:ℤ) + 719829427160), (2945781605819915941478400*(m:ℤ)^4 + 5473512287971642082488320*(m:ℤ)^3 + 3813843926948774751736704*(m:ℤ)^2 + 1181074294925407922607568*(m:ℤ) + 137158518759557926778440), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 176401, k = m + 0. Witnesses: ['72072*k + 35282', '77915597760*k**2 + 76283383176*k + 18671340246', '2996753760*k**2 + 2933976276*k + 718128471'] -/
theorem cls_360360_176401 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 176401)*x*y - (360360*(m:ℤ) + 176401)*x*z - (360360*(m:ℤ) + 176401)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 35282), (77915597760*(m:ℤ)^2 + 76283383176*(m:ℤ) + 18671340246), (2996753760*(m:ℤ)^2 + 2933976276*(m:ℤ) + 718128471), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 160021, k = m + 0. Witnesses: ['72072*k + 32006', '77915597760*k**2 + 69200147016*k + 15364896378', '2996753760*k**2 + 2661544116*k + 590957553'] -/
theorem cls_360360_160021 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 160021)*x*y - (360360*(m:ℤ) + 160021)*x*z - (360360*(m:ℤ) + 160021)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 32006), (77915597760*(m:ℤ)^2 + 69200147016*(m:ℤ) + 15364896378), (2996753760*(m:ℤ)^2 + 2661544116*(m:ℤ) + 590957553), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 61741, k = m + 0. Witnesses: ['72072*k + 12350', '77915597760*k**2 + 26700730056*k + 2287504050', '2996753760*k**2 + 1026951156*k + 87980925'] -/
theorem cls_360360_61741 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 61741)*x*y - (360360*(m:ℤ) + 61741)*x*z - (360360*(m:ℤ) + 61741)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 12350), (77915597760*(m:ℤ)^2 + 26700730056*(m:ℤ) + 2287504050), (2996753760*(m:ℤ)^2 + 1026951156*(m:ℤ) + 87980925), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 1357021, k = m + 0. Witnesses: ['2450448*k + 271411', '883043441280*k**2 + 195608885472*k + 10832659607', '3787433493197034781900800*k**4 + 1677959678472219834531840*k**3 + 278772091394228589725568*k**2 + 20584226303340391115424*k + 569968783057510113431'] -/
theorem cls_12252240_1357021 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 1357021)*x*y - (12252240*(m:ℤ) + 1357021)*x*z - (12252240*(m:ℤ) + 1357021)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 271411), (883043441280*(m:ℤ)^2 + 195608885472*(m:ℤ) + 10832659607), (3787433493197034781900800*(m:ℤ)^4 + 1677959678472219834531840*(m:ℤ)^3 + 278772091394228589725568*(m:ℤ)^2 + 20584226303340391115424*(m:ℤ) + 569968783057510113431), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10696141, k = m + 0. Witnesses: ['2450448*k + 2139235', '883043441280*k**2 + 1541786998752*k + 672987035063', '3787433493197034781900800*k**4 + 13225659000387654554173440*k**3 + 17318923517922826229958528*k**2 + 10079568706746701607917472*k + 2199856096904781028404215'] -/
theorem cls_12252240_10696141 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10696141)*x*y - (12252240*(m:ℤ) + 10696141)*x*z - (12252240*(m:ℤ) + 10696141)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 2139235), (883043441280*(m:ℤ)^2 + 1541786998752*(m:ℤ) + 672987035063), (3787433493197034781900800*(m:ℤ)^4 + 13225659000387654554173440*(m:ℤ)^3 + 17318923517922826229958528*(m:ℤ)^2 + 10079568706746701607917472*(m:ℤ) + 2199856096904781028404215), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 340201, k = m + 0. Witnesses: ['72072*k + 68042', '2885762880*k**2 + 5448731288*k + 2571995166', '1441320126851404800*k**4 + 5442835324847880960*k**3 + 7707636170882535888*k**2 + 4851038256171291184*k + 1144931385992356911'] -/
theorem cls_360360_340201 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 340201)*x*y - (360360*(m:ℤ) + 340201)*x*z - (360360*(m:ℤ) + 340201)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 68042), (2885762880*(m:ℤ)^2 + 5448731288*(m:ℤ) + 2571995166), (1441320126851404800*(m:ℤ)^4 + 5442835324847880960*(m:ℤ)^3 + 7707636170882535888*(m:ℤ)^2 + 4851038256171291184*(m:ℤ) + 1144931385992356911), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 10660861, k = m + 0. Witnesses: ['2450448*k + 2132174', '3335941889280*k**2 + 5805310342832*k + 2525645626872', '2945781605819915941478400*k**4 + 10252682445665491721809920*k**3 + 13381528834825912101204864*k**2 + 7762318242351599798247376*k + 1688528602728030843683112'] -/
theorem cls_12252240_10660861 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 10660861)*x*y - (12252240*(m:ℤ) + 10660861)*x*z - (12252240*(m:ℤ) + 10660861)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 2132174), (3335941889280*(m:ℤ)^2 + 5805310342832*(m:ℤ) + 2525645626872), (2945781605819915941478400*(m:ℤ)^4 + 10252682445665491721809920*(m:ℤ)^3 + 13381528834825912101204864*(m:ℤ)^2 + 7762318242351599798247376*(m:ℤ) + 1688528602728030843683112), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 307441, k = m + 0. Witnesses: ['72072*k + 61490', '2885762880*k**2 + 4924047128*k + 2100505238', '1441320126851404800*k**4 + 4918718915083733760*k**3 + 6294696956346406608*k**2 + 3580264651256941648*k + 763636542010820335'] -/
theorem cls_360360_307441 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 307441)*x*y - (360360*(m:ℤ) + 307441)*x*z - (360360*(m:ℤ) + 307441)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 61490), (2885762880*(m:ℤ)^2 + 4924047128*(m:ℤ) + 2100505238), (1441320126851404800*(m:ℤ)^4 + 4918718915083733760*(m:ℤ)^3 + 6294696956346406608*(m:ℤ)^2 + 3580264651256941648*(m:ℤ) + 763636542010820335), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 12252240k + 7423921, k = m + 0. Witnesses: ['2450448*k + 1484791', '883043441280*k**2 + 1070116119072*k + 324205031927', '3787433493197034781900800*k**4 + 9179601912015503452323840*k**3 + 8343224846155394924496768*k**2 + 3370245439621042221823584*k + 510528956101213086015671'] -/
theorem cls_12252240_7423921 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(12252240*(m:ℤ) + 7423921)*x*y - (12252240*(m:ℤ) + 7423921)*x*z - (12252240*(m:ℤ) + 7423921)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(2450448*(m:ℤ) + 1484791), (883043441280*(m:ℤ)^2 + 1070116119072*(m:ℤ) + 324205031927), (3787433493197034781900800*(m:ℤ)^4 + 9179601912015503452323840*(m:ℤ)^3 + 8343224846155394924496768*(m:ℤ)^2 + 3370245439621042221823584*(m:ℤ) + 510528956101213086015671), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 349021, k = m + 0. Witnesses: ['72072*k + 69810', '8657288640*k**2 + 16770457704*k + 8121718670', '998917920*k**2 + 1935052812*k + 937121385'] -/
theorem cls_360360_349021 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 349021)*x*y - (360360*(m:ℤ) + 349021)*x*z - (360360*(m:ℤ) + 349021)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 69810), (8657288640*(m:ℤ)^2 + 16770457704*(m:ℤ) + 8121718670), (998917920*(m:ℤ)^2 + 1935052812*(m:ℤ) + 937121385), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring

/-- class n = 360360k + 201601, k = m + 0. Witnesses: ['72072*k + 40326', '8657288640*k**2 + 9687221544*k + 2709920642', '998917920*k**2 + 1117756332*k + 312683151'] -/
theorem cls_360360_201601 (m : ℕ) : ∃ x y z : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ -(360360*(m:ℤ) + 201601)*x*y - (360360*(m:ℤ) + 201601)*x*z - (360360*(m:ℤ) + 201601)*y*z + 5*x*y*z = 0 := by
  have hm : (0:ℤ) ≤ (m:ℤ) := by positivity
  refine ⟨(72072*(m:ℤ) + 40326), (8657288640*(m:ℤ)^2 + 9687221544*(m:ℤ) + 2709920642), (998917920*(m:ℤ)^2 + 1117756332*(m:ℤ) + 312683151), ?_, ?_, ?_, ?_⟩
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · nlinarith [hm, pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7, pow_nonneg hm 8]
  · ring
