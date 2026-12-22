import PaperAlignment.PowerLensVault
import PaperAlignment.EarlierFocusedBaseRows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRiskInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem lens_short_risk (w₀ : ℝ) (hK : 6*(K₀+2) ≤ historyExponent m) (hA : 1 ≤ A)
    (hs : (ν₀).real ((h₀).safe (obs))ᶜ ≤ Real.exp (-256*((historyExponent m+K₀+60)*A)))
    (hD : (ν₀).real D' ≤ 2*Real.exp (-(256*(2*historyExponent m+62))*A))
    (hE : (ν₀).real E' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H w₀)).val)*A)) :
    (ν₀).real ((h₀).safe (obs) ∩ D'ᶜ ∩ E'ᶜ)ᶜ ≤
      Real.exp (-256*((historyExponent m+(K₀-1)+60)*A)) := by
  let ε := Real.exp (-256*((historyExponent m+K₀+60)*A))
  have hr := historyExponent_nonneg m
  have ha := s.pos
  have hD₁ : (ν₀).real D' ≤ 2*ε :=
    hD.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hK ha.le,mul_nonneg hr ha.le,ha])) (by norm_num))
  have hE₁ : (ν₀).real E' ≤ 3*ε := by
    have hc₀ : 256*(frozenExponent q m.H w₀+12) ≤ (plateDepth (frozenExponent q m.H w₀)).val :=
      le_max_right _ _
    have hc₁ : 256*(historyExponent m+K₀+60) ≤ 5*(plateDepth (frozenExponent q m.H w₀)).val := by
      linarith only [hc₀,frozenExponent_history m w₀,hr,hK]
    exact hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc₁ ha.le])) (by norm_num))
  rw [Set.compl_inter,Set.compl_inter,compl_compl,compl_compl]
  have hbound := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hs hD₁)) hE₁)
  refine hbound.trans ?_
  rw [show -256*((historyExponent m+(K₀-1)+60)*A) =
      256*A + -256*((historyExponent m+K₀+60)*A) by ring,Real.exp_add]
  exact le_trans (le_of_eq (show ε+2*ε+3*ε = 6*ε by ring))
    (mul_le_mul_of_nonneg_right (by linarith only [hA,Real.add_one_le_exp (256*A)]) (Real.exp_pos _).le)

theorem lens_long_local (p : PT)
    (h : d.LensLongTwins hσ₁ e D' E' p.1 128 U₀ R δ S)
    (hD : MeasurableSet D') (hE : MeasurableSet E')
    (hrisk : (ν₀).real ((h₀).safe (obs) ∩ D'ᶜ ∩ E'ᶜ)ᶜ ≤ Real.exp (-256*((historyExponent m+(K₀-1)+60)*A)))
    (hA₀ : 1 ≤ A) (hH : 0 ≤ H) (hR : 0 ≤ R) (hnear : dist p.1 p.2 ≤ R/240)
    (hg : Bound ν₀ 256 (d.shortRowEntry hσ₁ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H)) :
    let T := d.shortRowEntry hσ₁ (Nat.zero_le (endIndex)) X e.bound e.arc p
    Bound ν₀ 128 (fun z => T z - (ν₀)[T | (rawInfo W (testing U₀ p.1)).space] z)
      (S * shortSize s (forward (r₀) w.2.1.2.1 X) * earlierDecayFloor δ (historyExponent m*A) (R/obsR) +
        Real.exp (-(K₀+1)*A)*H) := by
  intro T
  let A₀ := (h₀).safe (obs)
  let A₁ := A₀ ∩ D'ᶜ ∩ E'ᶜ
  have hm : MeasurableSet A₁ := (((h₀).safe_meas e.bound).inter hD.compl).inter hE.compl
  have hc := (rawInfo W (testing U₀ p.1)).le
  let H₀ := Real.exp (-(K₀-1)*A)*H
  have hg₀ : Bound ν₀ 256 T (Real.exp ((historyExponent m+(K₀-1)+56)*A)*H₀) := by
    unfold H₀
    rw [←mul_assoc,←Real.exp_add]
    refine hg.mono (le_of_eq ?_)
    ring_nf
  have he : Real.exp (-(K₀+1)*A)*H = Real.exp (-2*A)*H₀ := by
    unfold H₀
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  rw [he]
  refine Twin.jump_local_transfer (hm:=hc) hA₀ (by unfold H₀; positivity) hm hrisk hg₀ ?_
  let V := forward (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := h
  have hu := (hY.scale (shortSize s V)).scale (earlierDecayFloor δ (historyExponent m*A) (R/obsR))
  rw [Real.norm_of_nonneg (shortSize_nn s V),
    Real.norm_of_nonneg (show 0 ≤ earlierDecayFloor δ (historyExponent m*A) (R/obsR) from (Real.exp_pos _).le)] at hu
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
  rw [h₁ ht.1.1.1,h₂ ht.2.1.1,norm_sub_rev]
  exact (hh ht.1.1.2 ht.2.1.2 ht.1.2 ht.2.2 ht.1.1.1 ht.2.1.1 p
    (by rw [dist_self]; positivity) hnear).trans_eq (by simp only [smul_eq_mul]; ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
