import Critical.SpatialRestartGreenBridge

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

theorem envelope {B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) {J : ℝ} (hJ : 0 < J) :
    ∃ C κ L : ℝ, 0 < κ ∧ κ ≤ J ∧ 1 ≤ L ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y β) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → 4*b.S ≤ a.S →
      Spatial.Smooth (Real.exp (-a.s)) κ C ∧
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, RoomLeg a b z x (Real.exp (-a.s)) κ L := by
  obtain ⟨C,c,hC,hc,h⟩ := Spatial.smooth
  obtain ⟨F,δ,hF,hδ,hf⟩ := Shot.chilled_price hd hB
  obtain ⟨D,γ,hD,hγ,hg⟩ := Alarm.Thermal.pulse_leg
  let k := min (min c J) (min δ γ)
  have hk : 0 < k := lt_min (lt_min hc hJ) (lt_min hδ hγ)
  have hk₁ : k ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hk₂ : k ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hk₃ : k ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  let A := Alarm.Thermal.factor k (16*γ)*D
  let W := (1+4*C)*A
  let L := max 1 (max F W)
  refine ⟨C,k,L,hk,(min_le_left _ _).trans (min_le_right _ _),le_max_left _ _,?_⟩
  intro Y _ a b G hG ha hb hs ht
  have hr := Real.exp_pos (-a.s)
  have hs' := h hr hs.1 hs.2 hk hk₁
  refine ⟨hs',?_⟩
  intro z hp x
  have hz : a.S ≤ 1 := pow_le_one₀ hr.le hs.1
  have hu := Reading.base_lower a hz
  have hd' : b.S ≤ a.S := by linarith only [ht,b.positive]
  have hnorm : LocalLeg (Shot.warm_pos b.positive)
      (((a.base⁻¹:ℝ):ℂ) • Reading.pulse a x) x (Real.exp (-a.s)) k (A/a.S^2) := by
    have hc : b.S/16 ≤ a.S/64 := by linarith only [ht]
    exact hg hs hG hk hk₃ (Shot.warm_pos b.positive) hc a.base_pos hu x
  refine ⟨scale_leg (a:=a) (b:=b) ?_, scale_leg (a:=a) (b:=b) ?_⟩
  · have hh := weaker hr hs.1 (hf a b hG ha hb hs ht z hp x) hk₂
    have he : (((a.base⁻¹:ℝ):ℂ) • Reading.earlierColumn a b z x) = Shot.chilled a b x z := by
      rw [Reading.earlierColumn_eq,Shot.chilled,Reading.exchange,smul_sub,← map_smul,← map_smul]
      rfl
    rw [he]
    exact hh.increase (div_le_div_of_nonneg_right
      ((le_max_left F W).trans (le_max_right _ _)) (sq_nonneg _))
  · rw [← map_smul]
    exact (bridge_growth hG (hb.trans ha) ha le_rfl hs' hd' hnorm).increase
      (div_le_div_of_nonneg_right ((le_max_right F W).trans (le_max_right _ _)) (sq_nonneg _))

end Critical.Shield.Method.Vary.Gauge.Board.Green
