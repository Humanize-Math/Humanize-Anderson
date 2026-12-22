import Critical.OriginJetPrice

/-! Scalar estimates at the first heat radius for the centered shape slot. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance chordMeanRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "μ" => (P : Measure Z)
variable {U B X : Z → Op} {L E V M R J : ℝ}

open Outer
variable {x g p d s : ℝ} {i : Cutoff} {φ ψ : UnitTorusMollifier}

def signedPrice (s C D L M R : ℝ) :=
  s*((4*(D*L)*L+M^2*R)+2*(C*L))

theorem signed_size (hs : 0 < s) (hu : s ≤ 1) (hx : 1600 ≤ x)
    (hc : Scale x (-45) (s*C)) (hd : Scale x 4 (s*D))
    (hl : Scale x (-44) L) (hm : Scale x 31 M) (hr : Scale x (-200) R) :
    Scale x (-81) (signedPrice s C D L M R) := by
  have he := ((hd.mul hl).mul hl).times 4 (by norm_num) (by linarith only [hx])
  have ht := ((Scale.one hr.big).shrink hs.le hu).mul (hm.sq.mul hr)
  have hc' := (hc.mul hl).times 2 (by norm_num) hr.big
  have h₀ := (he.add ht (l:=-82) (by decide) (by decide)).add hc'
    (l:=-81) (by decide) (by decide)
  convert h₀ using 1
  unfold signedPrice
  ring

def signedFieldCost (φ ψ : UnitTorusMollifier) (i : Cutoff) (s g c D p R : ℝ) :=
  let T := amplitudeSq i s g
  let v := waveFactor φ*Real.sqrt T
  let B := 400*p^9*s
  signedPrice s (jetCost ψ i g) (D/i.ε^2)
    (4*(B*defectPrice v (T^2/s) (doubleFactor φ*T/s) |c-1|)+v) (B*(p/s)) R

theorem signed_field_size (hs : 0 < s) (hu' : s ≤ 1) (hx : 1600 ≤ x)
    (hD : Scale x 1 D) (hp : Scale x 3 p) (hu : Scale x 3 (s/i.ε^2))
    (hg : Scale x (-49) g) (hd : Scale x (-94) (s*|d-1|))
    (h₁ : waveFactor φ ≤ x) (h₂ : doubleFactor φ ≤ x)
    (h₄ : Real.sqrt (energyPrice ψ) ≤ x)
    (hr : Scale x (-200) R) :
    Scale x (-81) (signedFieldCost φ ψ i s g d D p R) := by
  have ht := hu.amplitude hg
  have hv := ht.root (by decide : (-92:ℤ) ≤ -46 + -46)
  have hw := hv.times _ (by unfold waveFactor; positivity) h₁
  have he := residual_size hs hx hp hw hd ht h₂
  refine signed_size hs hu' hx (hu.first hg h₄) ?_ (he.add hw (by decide) (by decide))
    (hp.value (by linarith only [hx]) hs) hr
  convert hD.mul hu using 1
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
end