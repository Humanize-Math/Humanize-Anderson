import Critical.OriginMassPrior
import Critical.ScoreClosed

/-! Continuity of individual local masks before taking the indicator
of a nonzero mask. In particular a bound on activation probability
passes to closed length endpoints without assuming zero probability
of ties. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Room
open Tangent
open VaryMatrix
open scoped ContinuousMap


private def two_tests (a b : Choice (Space Ω)) (z : Space Ω) : Choice Bool where
  F i y := if i = true then a.F z y else b.F z y
  measurable := Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((a.measurable.comp measurable_prodMk_left).comp measurable_snd)
    ((b.measurable.comp measurable_prodMk_left).comp measurable_snd)
  range i y := by
    split
    · exact a.range _ _
    · exact b.range _ _

private theorem adjusted (m : Method q.setup) {t E L : ℝ} (a b : Choice (Space Ω)) (z : Space Ω)
    (η : Space Ω → C(UnitTorus,ℝ)) (ht : 0 < t) (hl : 0 ≤ L) (hs : Switch L)
    (he : ∀ y, |a.F z y - b.F z y| ≤ E) (x : UnitTorus) :
    |a.mask m.d ht η z x - b.mask m.d ht η z x| ≤ 2*L*E := by
  let c := two_tests a b z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have hh := c.mask_diff m.d ht ξ (u := true) (v := false)
    (x := x) (E := E) hs hl rfl (fun y _ => he y)
  exact hh


def gateValue (h : s.Room w) (j : ℕ) (z : Space Ω) (x : UnitTorus) :=
  m.amplitude W s.grid h.symbol ⌊A⌋₊ j (h.stage j) z x

variable (h : s.Room w) {b : ℕ → Input} (g : ∀ i, s.Room (b i))

theorem gate_limit (hj : j < s.grid.k) (hb : Tendsto b atTop (𝓝 w))
    {z : Space Ω} (hs : Tendsto (fun n => (g n).source.V z) atTop (𝓝 (h.source.V z)))
    (x : UnitTorus) :
    Tendsto (fun n => (g n).gateValue j z x) atTop (𝓝 (h.gateValue j z x)) := by
  obtain ⟨L,hL,hS⟩ := switch_exists
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let M := q.setup.potential/s.startTime
  let δ := 10*q.setup.δ
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  let D := VaryMatrix.budget t δ M
  have hD : 0 ≤ D := by unfold D VaryMatrix.budget; positivity
  let u (n : ℕ) := max (dist (b n) w) ‖(g n).source.V z - h.source.V z‖
  let e (n : ℕ) := C*u n*D
  have he : Tendsto e atTop (𝓝 0) := by
    have hu := (tendsto_iff_dist_tendsto_zero.mp hb).max (tendsto_iff_norm_sub_tendsto_zero.mp hs)
    simpa only [e,u,max_self,mul_zero,zero_mul] using (hu.const_mul C).mul_const D
  have hm' : Tendsto
      (fun n => 2*L*((L/m.H+L/δ)*(e n*(2*m.H+1+6*δ)))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((he.mul_const (2*m.H+1+6*δ)).const_mul (L/m.H+L/δ)).const_mul (2*L)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm'
  have hu : 0 ≤ u n := le_trans dist_nonneg (le_max_left _ _)
  have hw : u n ≤ C*u n := le_mul_of_one_le_left hu hC
  have he : 0 ≤ C*u n := hu.trans hw
  have hf := mul_nonneg he hD
  have h₀ (i k) := ((g n).matrix_dist h i k).trans (le_max_left _ _ :
    dist (b n) w ≤ u n)
  have hb : ‖((g n).stage j).V z - (h.stage j).V z‖ ≤ C*u n :=
    hc z (g n).cube h.cube (g n).source h.source rfl rfl
      ((g n).stages hj.le z) (h.stages hj.le z) hu h₀ (le_max_right _ _)
  have hh := h.stages hj z j (Nat.lt_succ_self _)
  have hg := (g n).stages hj z j (Nat.lt_succ_self _)
  have hup := Frozen.compare_fixed hd q.setup.small ht (g n).cube h.cube ((g n).kinetic_stage j)
    (h.kinetic_stage j) hh.2 he (fun i k => (h₀ i k).trans hw)
    ((g n).decision_pick.trans h.decision_pick.symm) hb hh.1
  have hlo := Frozen.compare_fixed hd q.setup.small ht h.cube (g n).cube (h.kinetic_stage j)
    ((g n).kinetic_stage j) hg.2 he (fun i k => by rw [abs_sub_comm]; exact (h₀ i k).trans hw)
    (h.decision_pick.trans (g n).decision_pick.symm) (by rwa [norm_sub_rev]) hg.1
  have hh' := (Frozen.above hd q.setup.small h.symbol).lower ht hh.2
  have hg' := (Frozen.above hd q.setup.small (g n).symbol).lower ht hg.2
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick,
    show matrixHeat (g n).data.G (g n).cube = (g n).symbol from rfl, (g n).decision_pick] at hup hlo
  rw [h.decision_pick] at hh'
  rw [(g n).decision_pick] at hg'
  have tq := decision_change ht hd hf hg' hh' hup hlo
    (m.probes r) m.pos hL.le hS (m.width.B*r) (m.C*(⌊A⌋₊:ℝ)*r)
  rw [Real.dist_eq]
  refine adjusted m (m.test s.grid (g n).symbol ⌊A⌋₊ j ((g n).stage j))
    (m.test s.grid h.symbol ⌊A⌋₊ j (h.stage j)) z (m.input W s.grid ⌊A⌋₊ j)
    (Real.sqrt_pos.mpr ht) hL.le hS ?_ x
  intro y
  rw [m.test_on_gap s.grid (g n).symbol _ _ _ _ hg.2,m.test_on_gap s.grid h.symbol _ _ _ _ hh.2,
    sensorRef,sensorRef,(g n).decision_pick,h.decision_pick]
  exact tq y

def eventAt (h : s.Room w) (j : ℕ) (i : Fin (s.grid.tiles j).n) :=
  m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
    h.symbol s.rolling_good.2.1.1 j i

theorem active_test (i : Fin (s.grid.tiles j).n) (z : Space Ω) :
    z ∈ h.eventAt j i ↔
      ∃ x, (s.grid.tiles j).label x = i ∧ h.gateValue j z x ≠ 0 := by
  rw [eventAt,Method.active,Paint.active_iff]
  apply exists_congr
  intro x
  rw [Rule.equation]
  rfl

private theorem outer_event {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {F : Set Z} (G : ℕ → Set Z) {T : ℝ} (hT : 0 ≤ T) (hg : ∀ i, μ.real (G i) ≤ T)
    (h : ∀ᵐ z ∂μ, z ∈ F → ∀ᶠ i in atTop, z ∈ G i) : μ.real F ≤ T := by
  let U (i : ℕ) := {z | ∀ k ≥ i, z ∈ G k}
  have hm : Monotone U := fun _ _ hi _ hz k hk => hz k (hi.trans hk)
  have he : μ F ≤ μ (⋃ i, U i) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with z hz hF
    exact mem_iUnion.mpr (eventually_atTop.mp (hz hF))
  rw [hm.measure_iUnion] at he
  refine ENNReal.toReal_le_of_le_ofReal hT (he.trans (iSup_le fun i => ?_))
  refine (measure_mono (show U i ⊆ G i from fun _ hz => hz i le_rfl)).trans ?_
  rw [← ofReal_measureReal (measure_ne_top μ (G i))]
  exact ENNReal.ofReal_le_ofReal (hg i)

theorem activation_limit {k : ℕ} (hk : k ≤ s.grid.k) (hr : 0 ≤ R)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, d.Activation k R) : h.Activation k R := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g he using hg
  intro j hj i
  refine outer_event (fun n => (g n).eventAt j i) hr (fun n => he n j hj i) ?_
  filter_upwards [h.source_limit g hb] with z hz hf
  obtain ⟨x,hx,hf⟩ := (h.active_test i z).mp hf
  filter_upwards [(h.gate_limit g (hj.trans_le hk) hb hz x).eventually_ne hf] with n hn
  exact ((g n).active_test i z).mpr ⟨x,hx,hn⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
