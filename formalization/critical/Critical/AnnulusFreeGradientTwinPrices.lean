import Critical.AnnulusFreeGradientTwinDebt
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
open Alarm.OffBall.Collar

private theorem prior_gap {k : ℕ} (hj : j < s.grid.k) (hk : k ≤ j) (z : Method.Tape j) :
    Screen.Lower h.symbol (Screen.form ((h.play j k).A z)) (s.grid.t (k+1)) (10*q.setup.δ) := by
  refine m.replay_gap h.data.i s.grid B h.data.c h.data.kinetic s.rolling_good.2.1.1 j
    h.cube s.width rfl h.standard s.rolling_good z ?_ k (hk.trans_lt hj)
  change s.startTime*‖-initialEffectivePotential B h.data.i.strength h.data.i.ε
    (h.data.c-1) (z 0)‖ ≤ 1/8
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left (initialEffectivePotential_norm_le (s.start 0).hb.le
    _ _ _) s.startTime_pos.le).trans ?_
  rw [data,(values h.pos w.2.1 h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,
    record_length,add_comm]
  exact h.clip

theorem paired_amounts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (h : s.Room w) {j : ℕ}, j < s.grid.k → h.PairedAmounts j M γ := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D :=
    (show 0 ≤ heatCost by unfold heatCost; positivity).trans (le_max_left _ _)
  obtain ⟨C,c₀,hC,hc₀,hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  obtain ⟨M,γ,hM,hγ,hd'⟩ := decisions m K hd hC hc₀
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  refine ⟨M,γ,hM,hγ,?_⟩
  filter_upwards [Method.meshes hp q.setup,Method.meshes hπ q.setup] with A hloc hπ s w h j hj
  let r := s.grid
  let i := h.data.i
  let d := h.data.kinetic
  let a := h.symbol
  let c := h.data.c
  let hn := s.rolling_good.2.1.1
  have hg : d.D = (matrixKinetic h.data.G h.cube).D := rfl
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (r.unit _ (hk.trans_lt hj))
  refine hd' i r B c d a hn j hj ⟨fun _ hk => h.prior_gap hj hk,?_,?_⟩
  · intro k hk y l
    exact (Method.weight_lower (Real.sqrt_pos.mpr (r.pos _)) (short k hk) hb y _).trans
      (hloc r k (hk.trans_lt hj) y l)
  · intro k hk u y R t w H l f hf
    let z := m.startAt i r B c d a hn j k
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have ht : w^2 = r.t (k+1) := Real.sq_sqrt (r.pos _).le
    have hz : z.ref.D = (matrixKinetic h.data.G h.cube).D :=
      (congrArg Kinetic.D (m.base_ref i r B c d a hn j k)).trans hg
    have hv : Decay.Prepared (z.V u) w (max heatCost D) :=
      Decay.Prepared.mono (m.replay_cost i r B c d a hn j s.width s.rolling_good k (hk.trans_lt hj) u)
        (le_max_left _ D)
    have hu : Decay.KernelCost f w α (max heatCost D) := by
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := h.data.G) (hG := h.cube)
      rw [hh]
      intro ψ κ hψ hκ
      exact (hmat hH' hw (short k hk) (hπ r _ (hk.trans_lt hj)) hψ hκ).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    have hg' : Screen.Lower f (Screen.form (z.A u)) (w^2) (10*q.setup.δ) := by
      rw [ht]
      exact hf.above.lower (r.pos _) (h.prior_gap hj hk u)
    have hh := hritz hw (short k hk) z u h.cube hz hv f hu hg' y
      ((m.probes w).p l y) (hloc r k (hk.trans_lt hj) y l) R H
    rw [ht] at hh
    exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary
