import PaperAlignment.PowerMicroTransfer
import PaperAlignment.PowerLp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Spatial Board Board.Green Tangent.Even.Pieces
local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)
variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem T_small_micro_transfer_sigma (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q : ℝ) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ {k : ℕ} {t : ℝ} (hk : k < s.grid.k) (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → Real.exp t^2 ≤ A^28*s.startTime →
        ∀ (y : UnitTorus) {ρ : ℝ}, 0 < ρ → ρ ≤ Real.exp t/A^20 →
        ∃ E : Set Pair, MeasurableSet E ∧ (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
          ∀ᵐ z ∂insideRefresh W y ρ, z ∉ E → h.Quiet k 28 y z.1 → h.Quiet k 28 y z.2 →
          ∀ p : UnitTorus × UnitTorus, let b := h.contact hk.le ht
          entrySizeRatio b p (Real.exp t) z.1 ≤ entrySizeRatio b p (Real.exp t) z.2 + A^(-1/8:ℝ)/2 := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  let d : Spatial.Deep.Depth := ⟨max 1 Q,le_max_left _ _⟩
  have hd := Spatial.Deep.depth_pos (Spatial.Deep.bump d)
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hC : 0 < ratioConst+1 := by linarith only [ratio_const_nonneg]
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ
    (by positivity : 0 ≤ 64*(Spatial.Deep.bump d).val),eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have hpw := (power_inputs W φ m hb b (ζ₀:=d) hp hT hh hδ hu).2
  obtain ⟨l,hsc,hin⟩ := (hpw.and
    (all_inward W φ m 2 (by norm_num) b hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  filter_upwards [hJ,base_arc16 (hsc J) zero_lt_one hC,micro_transfer W φ m B d,eventually_ge_atTop ((1024/β)^2)]
    with A ha hbase hcost hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro k t hk ht ht' hτ y ρ hρ hr
  have hv := s.valid hx
  have hw := hbase h hk.le ht ht' hv (ha _ (s.at_length x) hv) hf
  have hu₀ := ht'.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)
  obtain ⟨E,hE,hp,he⟩ := hcost h hk ht hu₀ hτ hw y hρ hr
  refine ⟨E,hE,hp.trans (Real.exp_le_exp.mpr ?_),he⟩
  exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right 1 Q)) s.pos.le

end Critical.Shield.Method.Vary.Gauge.Room
end
