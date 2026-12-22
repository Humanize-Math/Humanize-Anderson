import Critical.LoopNoise

/-! The three contractions of the linear mode with the cubic term.
The formula includes repeated indices and the zero lattice mode. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

theorem covariance_zero (φ : UnitTorusMollifier) (ε : ℝ) : covariance φ ε 0 = 1 := by
  have he : ε • periodicFrequency 1 0 = 0 := by ext;simp [periodicFrequency,gridPoint]
  have hh (x : Coordinates 4) : twisted φ 0 x = (φ.φ x : ℂ) := by
    simp [twisted,spatialCharacter]
  rw [covariance,he,TwoLoop.Return.spectrum,transform]
  simp_rw [hh,integral_complex_ofReal,φ.mass]
  simp

theorem raw_origin (j : Grid 4) :
    rawCov φ W i 0 j = (if 0 = j then 1 else 0 : ℂ) := by
  simpa only [neg_zero,covariance_zero,Complex.ofReal_one,one_mul] using
    contracted_noise φ W i 0 j

theorem diagonal_noise (j : Grid 4) :
    rawCov φ W i (-j) j = (covariance φ i.ε j : ℂ) := by
  rw [contracted_noise,if_pos rfl,mul_one]

theorem even_power (j : Grid 4) :
    power P (noise φ W i) (-j) = covariance φ i.ε j := by
  rw [← noise_power φ W i j,power,power]
  simp_rw [noise_repr,← ξ_conj,Complex.norm_conj]

def double_pair (j : Grid 4) :=
  (∫ x, conj (centeredPair P (monomial φ W i 0) k x) *
    centeredPair P (monomial φ W i 0) j x ∂μ).re

def triple_pair (j : Grid 4) :=
  (∫ x, ξ φ W i 0 x * ξ φ W i (-k) x * ξ φ W i (k-j) x * ξ φ W i j x ∂μ).re

theorem two_contractions (j : Grid 4) :
    double_pair φ W i k j = covariance φ i.ε k ^ 2 *
      ((if k=j then 1 else 0)+(if -k=j then 1 else 0)) := by
  rw [double_pair,(wick_cross φ W i 0 k j).2,twoPairs,zero_sub,zero_sub,even_power,
    noise_power,sq]
  simp only [neg_eq_iff_eq_neg]

theorem three_contractions (j : Grid 4) :
    triple_pair φ W i k j =
      (if k=0 then covariance φ i.ε j else 0) +
      (if k=j then covariance φ i.ε k else 0) +
      (if j=0 then covariance φ i.ε k else 0) := by
  rw [triple_pair,gaussian_four]
  change (rawCov φ W i 0 (-k) * rawCov φ W i (k-j) j +
    rawCov φ W i 0 (k-j) * rawCov φ W i (-k) j +
    rawCov φ W i 0 j * rawCov φ W i (-k) (k-j)).re = _
  rw [raw_origin,raw_origin,raw_origin,Complex.add_re,Complex.add_re]
  congr 2
  · by_cases h : k = 0
    · subst k
      simp [diagonal_noise]
    simp [h,eq_comm (a := (0 : Grid 4))]
  · by_cases h : k = j
    · subst j
      simp [diagonal_noise]
    simp [sub_eq_zero,h,eq_comm (a := (0 : Grid 4))]
  by_cases h : j = 0
  · subst j
    simp [diagonal_noise]
  simp [h,eq_comm (a := (0 : Grid 4))]

end Critical.Trajectory.FirstContact.Outer
