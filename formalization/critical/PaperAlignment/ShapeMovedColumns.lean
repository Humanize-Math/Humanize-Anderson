import PaperAlignment.ShapeMovedSpatial
import Critical.AnnulusFreeGradientTwinDone

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance movedg_sensorcolumns_physicalColumnsSensorColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


theorem shape_radial_sensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), let r := Real.sqrt (s.grid.t (j+1))
      ∀ {κ : ℝ}, κ ≤ b → ∀ z x i,
        ‖weightedColumn κ r x (h.selected hj z ((m.probes r).p i x))‖ ≤ C*r^2 := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨c,hc,charge⟩ := Decay.Cone.weighted_inverse hd hD' zero_lt_one hα
  refine ⟨c/8,2/(10*q.setup.δ)*max K 0,by positivity,by positivity,?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hp) q.setup] with A hA φ s w h j hj r κ hk z x i
  obtain ⟨hπ,hloc⟩ := hA s.grid j hj
  let G := Frozen.matrix (10*q.setup.δ)
  have hG : matrixCube G (1/8) := Frozen.cube hd q.setup.small
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have ht : r^2 = s.grid.t (j+1) := Real.sq_sqrt (s.grid.pos _).le
  have hv : Decay.Prepared ((h.frozenStage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.frozen_decay hj z hr ((s.grid.step j hj).1.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost (matrixHeat G hG) r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat hG hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower (matrixHeat G hG) (Screen.form ((h.frozenStage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.frozen_above.lower (s.grid.pos _) (h.frozen_gap hj z)
  have h' : IsDomainInverse (Local.op (matrixHeat G hG) ((h.frozenStage j).A (restore W z))
      (r^2)) (h.selected hj z) := by
    rw [ht]
    exact Frozen.Reference.inverse h hj z h.frozen_above
  have hw := charge hr hu (h.frozenStage j) (restore W z) h.cube (h.frozen_stage_principal j)
    hv (matrixHeat G hG) ha hg h' x ((m.probes r).p i x)
  refine (weightedColumn_reverse hr hu hc.le (show 3*κ ≤ 2*c/3 by linarith) x _).trans
    (hw.trans ?_)
  rw [mul_right_comm _ (max K 0)]
  exact mul_le_mul_of_nonneg_left ((hloc x i).trans (le_max_left _ _)) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance movedg_singles_physicalColumnsSinglesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


theorem shape_single_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 → ∀ {κ : ℝ}, 0 < κ → κ ≤ b →
        ∀ {z}, h.UnweightedRows (h.contact hk ht) k (Real.exp t) (N^(inputPower θ n)) z →
          h.SingleRows (h.contact hk ht) k n κ (Real.exp t) N θ z := by
  obtain ⟨b₁,C₁,hb₁,_,hw⟩ := radial_columns Ω q
  obtain ⟨b₂,C₂,hb₂,_,hw'⟩ := shape_radial_sensors W m B hp
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 hw'
  refine ⟨min b₁ b₂/64,by positivity,?_⟩
  intro θ hθ hu n
  filter_upwards [eventually_ge_atTop A₀,input_allowance hθ hu n C₁,input_allowance hθ hu n C₂]
    with N hn hn₁ hn₂ A hNA φ s w h₀ k hk t ht hl hπ κ hκ hb z hz
  obtain ⟨hs,hx⟩ := hz
  have hb' : 64*κ ≤ min b₁ b₂ := by linarith
  let Z := N^(inputPower θ n)
  have hZ : 0 < Z := hn₁.1
  refine ⟨?_,?_⟩
  · intro j hj hlt x l
    let r := Real.sqrt (s.grid.t (j+1))
    have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
    have hg := hA A (hn.trans hNA) h₀ hj ((show 14*(2*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_right _ _))) z x l
    have hu := hs j hj hlt x l
    have he : r^4 = (r^2)^2 := by ring
    change ScaledSixteenth _ x 0 r (Z*r^4) at hu
    rw [he] at hu
    have hd := ScaledSixteenth.interpolate hr (le_refl (14*(2*κ))) hZ
      (sq_pos_of_pos hr) hu hg hn₂.2.2.2.1
    rw [← he] at hd
    exact hd
  · intro x
    let a := h₀.contact hk ht
    have ht₀ := a.positive
    have ht' : 0 < a.S / 16 := by positivity
    have hle : a.S/32 ≤ a.S/16 := by linarith only [ht₀]
    have h₁ := hw h₀ hk ht hl hπ ht' hle (le_refl _) ((show 14*(4*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    have h₂ := hw h₀ hk ht hl hπ ht' hle (le_refl _) ((show 16*κ ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    refine ⟨?_,(hx x).mono (Real.exp_pos _) hZ.le hn₁.2.1,h₂.trans hn₁.2.2.1⟩
    have h := ScaledSixteenth.interpolate (u:=column a z ht' x) (x:=x) (C:=C₁) (Real.exp_pos t) (le_refl (14*(4*κ))) hZ
      zero_lt_one (by simpa only [one_pow,mul_one] using hx x)
      (by simpa only [mul_one] using h₁) hn₁.2.2.2.2
    simpa only [one_pow,mul_one] using h

end Gauge.Room
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedg_singlerows_singleGradientEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))


theorem shape_single_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {M A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {j : ℕ} (hj : j ≤ Tangent.Radii.count N A θ) {κ : ℝ}, 0 < κ → κ ≤ b →
        d.UnweightedData hj n → d.SingleData hj n κ := by
  obtain ⟨b,hb,h⟩ := Room.shape_single_columns W m B hp
  refine ⟨b,hb,?_⟩
  intro θ hθ hu n
  filter_upwards [h hθ hu n,eventually_ge_atTop (100*(2*Real.pi))] with
    N hn hm φ M A w s d j hj κ hk hb' hd
  let a := s.scheduled d.fit d.small hj
  have hr := d.fit.pos hj
  have hA := hm.trans d.fit.low
  have hπ := Real.pi_pos
  have hle : Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr ((d.radius_upper hj).trans (by linarith only [hπ,hA] : -A/100 ≤ 0))
  have hl : 2*Real.pi*Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (d.radius_upper hj))
      (by positivity)) ?_
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [hA,Real.add_one_le_exp (A/100)]
  obtain ⟨E,hE,hμ,he⟩ := hd
  refine ⟨E,hE,hμ,?_⟩
  filter_upwards [he] with z hz hne hs
  have hh := hn d.fit.low d.room.self_of_nhds a.bound a.arc hle hl hk hb' (z:=z)
  rw [Real.exp_log hr] at hh
  exact hh (hz hne hs)

end Board
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedg_twinprices_annulusTwinReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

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

private theorem shape_prior_gap {k : ℕ} (hj : j < s.grid.k) (hk : k ≤ j) (z : Method.Tape j) :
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

theorem shape_paired_amounts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input}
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
  filter_upwards [Method.meshes hp q.setup,Method.meshes hπ q.setup] with A hloc hπ φ s w h j hj
  let r := s.grid
  let i := h.data.i
  let d := h.data.kinetic
  let a := h.symbol
  let c := h.data.c
  let hn := s.rolling_good.2.1.1
  have hg : d.D = (matrixKinetic h.data.G h.cube).D := rfl
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (r.unit _ (hk.trans_lt hj))
  refine hd' i r B c d a hn j hj ⟨fun _ hk => h.shape_prior_gap hj hk,?_,?_⟩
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
      exact hf.above.lower (r.pos _) (h.shape_prior_gap hj hk u)
    have hh := hritz hw (short k hk) z u h.cube hz hv f hu hg' y
      ((m.probes w).p l y) (hloc r k (hk.trans_lt hj) y l) R H
    rw [ht] at hh
    exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedg_twinselected_annulusTwinSelectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

local notation "r₁" => Real.sqrt (τ)

private theorem shape_selected_decay {C d r δ g : ℝ} (hd : 0 < δ) (hC : 0 < C)
    (hg : g ≤ d/8) (hr : 0 ≤ R/r) :
    C*Real.exp (-d*(R/4/r)) ≤ δ*(Real.sqrt (C/δ)*Real.exp (-(g*(R/r))))^2 := by
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,mul_div_cancel₀ _ hd.ne',sq,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have he := mul_le_mul_of_nonneg_right hg hr
  rw [show -d*(R/4/r) = -(d/4)*(R/r) by ring]
  linarith only [he]

/-- Exponential control for the columns defining the decision probes.
The radius of agreement is independent of the compression radius. -/
theorem shape_matched_selected (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), let r := Real.sqrt (s.grid.t (j+1))
      ∀ {x : UnitTorus} {R : ℝ}, D*r ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      ∀ l : Fin (m.probes r).m, let f := (m.probes r).p l x
        ‖h.selected hj z f - h.selected hj z' f‖ ≤
          s.grid.t (j+1)*(C*Real.exp (-(γ*(R/r)))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := shape_paired_amounts W m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨C,d,hC,hd,hf⟩ := shape_frozen_ritz (W:=W) (B:=B) q.setup.pos hb K
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  let ε := Real.sqrt (C/δ)
  have he : 0 < ε := Real.sqrt_pos.mpr (div_pos hC hδ)
  let γ := min (θ/4) (d/8)
  have hg : 0 < γ := by unfold γ;positivity
  refine ⟨D,5*(ε+L*(ε+|K|/δ)/δ),γ,hD,by positivity,hg,?_⟩
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  filter_upwards [hm,Method.meshes (hπ.and hp) q.setup] with A ha hu φ s w h j hj r x R hR z z' hx l f
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ht : s.grid.t j ≤ r^2 :=
    (s.grid.step j hj).1.trans_eq (Real.sq_sqrt (s.grid.pos _).le).symm
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr ht hR
  obtain ⟨hπ',hl⟩ := hu s.grid j hj
  have hz := hf rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above hπ' hl
  obtain ⟨hk,ht₁⟩ := hz z x l
  have ht₂ := (hz z' x l).2
  have ht₃ := shape_selected_decay hδ hC (min_le_right (θ/4) (d/8))
    (div_nonneg hR'.le hr.le)
  refine (h.chosenStage hj z).twin_gain (h.chosenStage hj z') hδ he.le hL.le
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (hk.trans (le_abs_self K)) ht₃ (ht₁ (R/4)) (ht₂ (R/4)) ?_
  intro u hsu
  rw [h.frozen_change hj]
  refine ((ha h hj).potential hj hM hx h₁ hsu).trans (mul_le_mul_of_nonneg_right
    (h₂.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))) hL.le

end Room
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedg_twintape_annulusTwinTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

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

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

/-- Exponential dependence on the agreement radius, including the
changes of every earlier decision for the two inputs. -/
theorem shape_matched_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R : ℝ}, D*Real.exp t ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      let a := h.contact hj.le ht
      ∀ {τ : ℝ} (hτ : 0 < τ), τ = a.S/16 →
        ‖a.G z (physicalHeatVector hτ x) - a.G z' (physicalHeatVector hτ x)‖ ≤
          C*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := shape_paired_amounts W m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨C,γ,hC,hγ,hf⟩ := drift_twin_columns q
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  refine ⟨D,C*(1+L),min γ (θ/4),hD,by positivity,by positivity,?_⟩
  filter_upwards [hm] with A ha φ s w h j hj t ht hs x R hR z z' hx a τ hτ he
  have hr := Real.exp_pos t
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have hl := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at hl
  rw [time,neg_neg] at hl
  have ht' := ht.2
  rw [Mesh.logPoint,min_eq_left hj] at ht'
  have hu : (Real.exp t)^2 ≤ s.grid.t (j+1) := by
    have hu := Real.exp_le_exp.mpr ht'
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hu
    exact (Real.le_sqrt hr.le (s.grid.pos _).le).mp hu
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr hl hR
  let e := L*Real.exp (-(θ/4*(R/Real.exp t)))
  have hb (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (R/5) x)) :
      (Real.exp t)^2*‖s.potentialAt j w z (u:H)-s.potentialAt j w z' (u:H)‖ ≤ e*‖(u:H)‖ := by
    have hu'' : Screen.Supported u (testing (R/4) x) :=
      hu'.mono fun _ hv hc => hv (fun hv' => hc
        (Metric.closedBall_subset_closedBall (by linarith only [hR'] : R/5 ≤ R/4) hv'))
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    exact ((ha h hj).potential hj hM hx h₁ hu'').trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₃ : dist x x ≤ R/240 := by rw [dist_self]; positivity
  have h₄ : 0 ≤ e := by unfold e;positivity
  refine (hf h hj.le ht hs hR'.le h₃ h₄ hb hτ he).trans ?_
  rw [mul_assoc C,add_mul,one_mul]
  have hs' : 0 ≤ R / Real.exp t := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs')))
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs')))
      hL.le)) hC.le

end Room
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedg_twinraw_annulusTwinRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {k : ℕ} {c r γ : ℝ} {a b : UnitTorus}


theorem shape_close_probes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ}, k ≤ s.grid.k → ∀ {a b : UnitTorus} {R r c : ℝ},
      0 < r → Real.sqrt (s.grid.t k) ≤ r → D*r ≤ R → dist b a ≤ R/8 →
      c^8 ≤ Real.exp (γ*(R/r)) →
      ∀ {z z' : ℕ → Ω}, matchOn k (m.restoredTape W φ h.data.i s.grid k z)
        (m.restoredTape W φ h.data.i s.grid k z') a (3*R) →
      ∀ {j : ℕ} (hj : j < s.grid.k), j < k →
        ∀ x : UnitTorus, dist x b ≤ 2*R → h.ProbeClose hj z z' x C c := by
  obtain ⟨D,C,γ,hD,hC,hγ,hh⟩ := shape_matched_selected W m B hp
  refine ⟨8*D,C,γ/2,by linarith only [hD],hC,by positivity,?_⟩
  filter_upwards [hh] with A hA φ s w h k hk a b R r c hr hs hR hb hc z z' hx j hj hj' x hxb
  have ht := s.grid.pos (j+1)
  let t := Real.sqrt (s.grid.t (j+1))
  have ht' : 0 < t := Real.sqrt_pos.mpr ht
  have hu : t ≤ r := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk)).trans hs
  have hl := mul_le_mul_of_nonneg_right hD hr.le
  have htR : t ≤ R/8 := by linarith only [hu,hR,hl]
  have hxa : dist x a ≤ 2*R+R/8 := (dist_triangle x b a).trans (add_le_add hxb hb)
  refine ⟨h.shared_input hj'.le hx (by linarith only [hxa,htR,ht']),?_⟩
  intro y hy l f
  have he := (h.shared_read hj'.le hx).shrink (y:=y) (ρ:=R/2)
    (by linarith only [dist_triangle y x a,hxa,hy,htR,ht'])
  have ht₀ : D*t ≤ R/2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (zero_le_one.trans hD),hR,htR,ht']
  have h₁ := hA h hj ht₀ he l
  have h₂ : c^8 ≤ Real.exp (γ*(R/2/t)) := by
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    rw [show γ/2*(R/r) = γ*(R/2/r) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by linarith only [htR,ht']) ht' hu) hγ.le
  refine (mul_le_mul h₂ h₁ (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  change Real.exp (γ*(R/2/t)) * (_*(C*Real.exp (-(γ*(R/2/t))))) = _
  rw [Real.exp_neg]
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary

end

