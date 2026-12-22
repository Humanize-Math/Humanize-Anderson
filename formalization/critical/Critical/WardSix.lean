import Critical.WardOdd

/-! The fifteen Wick pairings of arbitrary Fourier coefficients
on one and the same probability space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardSixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardSixProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward

def wick4 (a b c d : I) :=
  rawCov φ W i a b * rawCov φ W i c d +
  rawCov φ W i a c * rawCov φ W i b d +
  rawCov φ W i a d * rawCov φ W i b c

def wick6 (a b c d e f : I) :=
  rawCov φ W i a b * wick4 φ W i c d e f +
  rawCov φ W i a c * wick4 φ W i b d e f +
  rawCov φ W i a d * wick4 φ W i b c e f +
  rawCov φ W i a e * wick4 φ W i b c d f +
  rawCov φ W i a f * wick4 φ W i b c d e

theorem fourth (a b c d : I) :
    (∫ x, ξ φ W i a x * (ξ φ W i b x * (ξ φ W i c x * ξ φ W i d x)) ∂μ) =
      wick4 φ W i a b c d := by
  simp_rw [← mul_assoc]
  exact gaussian_four φ W i a b c d

theorem sixth (a b c d e f : I) :
    (∫ x, ξ φ W i a x * ξ φ W i b x * ξ φ W i c x *
      ξ φ W i d x * ξ φ W i e x * ξ φ W i f x ∂μ) = wick6 φ W i a b c d e f := by
  let v : Fin 5 → I := ![b,c,d,e,f]
  let s : Finset (Fin 5) := {0,1,2,3,4}
  have hh := mode_integral W φ i a v s
  have he (F : Fin 5 → ℂ) : ∑ l ∈ s, F l = F 0+F 1+F 2+F 3+F 4 := by
    simp [s,add_assoc]
  have h0 : s.erase 0 = {1,2,3,4} := by decide
  have h1 : s.erase 1 = {0,2,3,4} := by decide
  have h2 : s.erase 2 = {0,1,3,4} := by decide
  have h3 : s.erase 3 = {0,1,2,4} := by decide
  have h4 : s.erase 4 = {0,1,2,3} := by decide
  rw [he,h0,h1,h2,h3,h4] at hh
  simpa [s,v,mul_assoc,fourth,wick6] using hh

theorem sixth_integrable (a b c d e f : I) :
    Integrable (fun x => ξ φ W i a x * ξ φ W i b x * ξ φ W i c x *
      ξ φ W i d x * ξ φ W i e x * ξ φ W i f x) μ := by
  simpa [Fin.prod_univ_succ,mul_assoc] using integrable_modes φ W i ![a,b,c,d,e,f]

end Critical.Trajectory.FirstContact.Outer
