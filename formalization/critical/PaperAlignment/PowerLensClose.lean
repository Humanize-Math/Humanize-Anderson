import PaperAlignment.PowerLensTwins
import PaperAlignment.EarlierFocusedBaseRows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

open scoped ProbabilityTheory
variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
theorem lens_first_local (p : PT)
    (h : d.LensFirstTwins hσ₁ e D' E' p.1 128 U₀ R δ S)
    (hD : MeasurableSet D') (hE : MeasurableSet E')
    (hrisk : (ν₀).real (d.jumpAllowed y D' E')ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hA₀ : 1 ≤ A) (hH : 0 ≤ H) (hR : 0 ≤ R) (hnear : dist p.1 p.2 ≤ R/240)
    (hg : Bound ν₀ 256 (d.shortRowEntry hσ₁ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H)) :
    let T := d.shortRowEntry hσ₁ (Nat.zero_le (endIndex)) X e.bound e.arc p
    Bound ν₀ 128 (fun z => T z - (ν₀)[T | (rawInfo W (testing U₀ p.1)).space] z)
      (S * shortSize s (forward (r₀) w.2.1.2.1 X) * earlierDecayFloor δ A (R/obsR) +
        Real.exp (-2*A)*H) := by
  intro T
  let A₀ := (h₀).safe (obs)
  let A₁ := d.jumpAllowed y D' E'
  have hm : MeasurableSet A₁ := d.jumpAllowed_meas e hD hE
  have hc := (rawInfo W (testing U₀ p.1)).le
  refine Twin.jump_local_transfer (hm:=hc) hA₀ hH hm hrisk hg ?_
  let V := forward (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := h
  have hu := (hY.scale (shortSize s V)).scale (earlierDecayFloor δ A (R/obsR))
  rw [Real.norm_of_nonneg (shortSize_nn s V),
    Real.norm_of_nonneg (show 0 ≤ earlierDecayFloor δ A (R/obsR) from (Real.exp_pos _).le)] at hu
  refine ⟨_,(hu.mono_measure Measure.restrict_le_self).mono (le_of_eq (by unfold V; ring)),?_⟩
  have hT : ∀ᵐ z ∂ν₀, z ∈ A₀ → T z = d.lensFirstEntry e hσ₁ V p z := by
    filter_upwards [(ae_restrict_iff' ((h₀).safe_meas e.bound)).mp
      ((h₀).tangentJet_eq d.room e.bound V)] with z hz h₁
    unfold T shortRowEntry
    rw [d.runningRow_block]
    change Reading.shortReport (obsA).positive hσ₁ (d.pointRow e (Nat.zero_le _) X z) p = _
    rw [d.point_eq,pointForce,d.U_first,Pi.zero_apply,sub_zero]
    change Reading.shortReport (obsA).positive hσ₁
      (Shot.sandwich (obsA) z V.2.1 ((h₀).tangentJet (obs) z V)) p = _
    rw [hz h₁,d.first_jet] <;> rfl
  filter_upwards [ae_restrict_of_ae (hy V),ae_restrict_mem (hm.prod hm),
    ae_restrict_of_ae ((Twin.first ν₀ hc).quasiMeasurePreserving.ae hT),
    ae_restrict_of_ae ((Twin.second ν₀ hc).quasiMeasurePreserving.ae hT)] with b hh ht h₁ h₂
  rw [h₁ ht.1.1,h₂ ht.2.1,norm_sub_rev]
  exact (hh ht.1.2.1.2 ht.2.2.1.2 ht.1.2.2 ht.2.2.2 ht.1.1 ht.2.1 p
    (by rw [dist_self]; positivity) hnear).trans_eq (by simp only [smul_eq_mul]; ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
