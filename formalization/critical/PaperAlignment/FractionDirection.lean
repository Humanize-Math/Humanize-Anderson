import PaperAlignment.FractionSelection
import PaperAlignment.FractionDamped
import PaperAlignment.CommonEndpointDetector

/-! Simultaneous local estimates, including perturbations of the base
point on the fixed physical strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (DirectionTest)


open Trajectory (StripPoint LocalRay NearLip physicalSpeed toPaper fromPaper)
variable {ι : Type} {F : ι → StripPoint → ℝ} {D₁ : Set StripPoint} {θ E : ℝ}
namespace Gauge

def CompactDomain (s : Gauge W φ m B N) (J R : ℝ) (p : StripPoint) : Prop :=
  let w := fromPaper p
  0 < p.2.1.2.1 ∧ w ∈ Plate β J N ∧
  dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/N^4)/2 ∧
  Through (s.rolling (-w.1) w.2.1) P (-N/100) (2*R)

theorem CompactDomain.drift {s : Gauge W φ m B N} {p : StripPoint} (h : s.CompactDomain J R p)
    (hb : β ≤ 1) (hn : 64 ≤ N) :
    |leading p.2.2-leading (fromPaper p).2.1| ≤ 36*N^(-1/200:ℝ) := by
  let w := fromPaper p
  obtain ⟨_,hp,hk,_⟩ := h
  have hn' : 1 ≤ N := by linarith
  have hpos := zero_lt_one.trans_le hn'
  have h₀ : N ≤ N^4 := by simpa using pow_le_pow_right₀ hn' (show 1 ≤ 4 by decide)
  have h₂ : (1/N^4)/2 ≤ 1/64 := by
    rw [div_div,mul_comm _ (2:ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hd,hu⟩ := leading_le hp.2.2 hb (hpos.trans_le hp.1)
  have hx : ‖kinetic w.2.1‖ ≤ 1/8 := hp.2.2.matrix
  refine (leading_close hd hu (cube _ hx) hk h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_div,neg_div,Real.rpow_neg hpos.le,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((Real.rpow_le_self_of_one_le hn' (by norm_num : (1/200:ℝ) ≤ 1)).trans
      (by linarith only [hn',h₀]))

def detectors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) (k : ι → ℝ) (f : ι → UnitTorusL2)
    (i : ι) := stripDetector W φ m B N (((k i)^70)⁻¹) (f i)

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem TensorPoint.direction_at (h : TensorPoint W φ m B J R N C θ M E)
    {s : Gauge W φ m B N} {p : StripPoint} (hp : s.CompactDomain J R p)
    (hb : β ≤ 1) (hn : 0 < N) (k : ι → ℝ) (f : ι → UnitTorusL2)
    (hk : ∀ i, k i ∈ Icc 1 (4*N)) (hf : ∀ i, ‖f i‖ ≤ E) :
    FieldSpeed.DirectionAt (detectors W φ m B N k f) N C θ (Real.exp (-N/100)) (fromPaper p) := by
  obtain ⟨_,hw,_,hy⟩ := hp
  obtain ⟨d,v,hd,ht⟩ := h.2 s _ hw hy
  obtain ⟨hg,hq⟩ := Plate.coupling hw hn le_rfl
  have hl := (leading_le hw.2.2 hb (hn.trans_le hw.1)).1
  obtain ⟨a,b,ρ,_,_,_,hm,hd,hk',_⟩ := hd
  refine ⟨hg,hl,hq,v,?_,?_,?_,?_⟩
  · let g := (fromPaper p).2.1.2.1
    let d₀ := leading (fromPaper p).2.1
    change |-2*g*v.2.1 + d₀*(g^2)^2| ≤ _ at hd
    rw [show -2*g*v.2.1 + d₀*(g^2)^2 = -(2*g*v.2.1-d₀*(g^2)^2) by ring,abs_neg] at hd
    exact hd
  · change ‖-kinetic v‖ ≤ _ at hk'
    rwa [norm_neg] at hk'
  · change |-v.1| * _ ≤ _ at hm
    rwa [abs_neg] at hm
  intro i
  obtain ⟨hu,hv,_⟩ := ht (k i) (hk i).1 (hk i).2 (f i) (hf i)
  have hi := zero_lt_one.trans_le (hk i).1
  unfold detectors
  rw [stripDetector_eq (s.endShot d.fit d.small) (by positivity)]
  exact ⟨hu,hv⟩

#print axioms TensorPoint.direction_at
end Board
end Gauge
end Critical.Shield.Method.Vary
