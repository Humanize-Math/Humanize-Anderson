import Critical.AnnulusFreeGradientActivation
import Critical.SpatialTotalUniform
import PaperAlignment.ShapeDriftCloud
import Critical.AnnulusFrozenPast


noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance shapeMovedSpatialLayout : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem segment_enlarged_past (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ᶠ N : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φₛ m L B N i c x hG hn r
      Start φₛ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, (∀ j < k, p.trusted (supply P) j) →
      Cloud.LocalPrice W φₛ p k κ (H+10) →
      (supply P).real {z | ¬ Cloud.CompactPast r
        (m.masksAt W φₛ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k J d (Real.exp (γ*N))} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.segment_locked_price W φ ψ prof hl hb H hκ
  refine ⟨J,hJ,fun d => ?_⟩
  have hd := Cloud.toll_pos J (3+d)
  refine ⟨4/(Cloud.toll J (3+d):ℝ),by positivity,?_⟩
  intro γ hγ he
  have hh : (Cloud.toll J (3+d):ℝ)*γ ≤ 4 := (le_div_iff₀' hd).mp he
  have hx : Tendsto (fun N => Real.exp (γ*N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)
  filter_upwards [h,Cloud.exponential_fee q.setup hH J (3+d) hγ hh,eventually_ge_atTop (4:ℝ),
    hx.eventually (eventually_ge_atTop 4)] with N hN hc h₁ hl'
  intro tₛ htₛ φₛ i c x G hG hn r p hp hm hd hv k ht hs
  have hi : N ≤ i.length := hp.low
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (by linarith only [h₁]) hp.offset q.setup.short
  let Y := m.active W φₛ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  have he := Cloud.scattering_before r Y k J (by positivity : 0 < Real.exp (γ*N)^(3+d))
    (Real.exp_pos (-(H+9)*i.length)).le hcount (hN htₛ hG hn r hp hm hd hv ht hs)
  refine (measureReal_mono ?_).trans (he.trans (hc r i.length hi _ _
    (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) (by positivity)
    (le_add_of_nonneg_right (by norm_num))))
  intro z hz hsc
  exact hz (Cloud.compact_before r Y k J d hl' (fun j y hy => ⟨y,rfl,hy⟩) hsc)



theorem segment_thin_law (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ K γ₀ : ℝ, 0 ≤ K ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ᶠ N : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φₛ m L B N i c x hG hn r
      Start φₛ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, k ≤ r.k →
      (∀ j < k, p.trusted (supply P) j) →
      (supply P).real {z | ¬ ThinPrefix r
        (m.masksAt W φₛ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k (Real.exp (γ*N)+2) K} ≤ Real.exp (-H*N) := by
  obtain ⟨D,C,b,hC,hb',hs⟩ := Alarm.OffBall.Collar.frozen_trials m prof
  obtain ⟨R,hr,hstab⟩ := m.uniform_stability D
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) hC hb'
  obtain ⟨J,hJ⟩ := exists_nat_gt ((H+9)/(β/2))
  have hd := Cloud.toll_pos J 1
  let δ₀ := TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  let K := (J:ℝ)*(2*(m.spreadAt δ₀ L B R+1)+1)^4
  refine ⟨K,4/(Cloud.toll J 1:ℝ),by unfold K; positivity,by positivity,?_⟩
  intro γ hγ he
  have hh : (Cloud.toll J 1:ℝ)*γ ≤ 4 := (le_div_iff₀' hd).mp he
  filter_upwards [hs,Cloud.exponential_fee q.setup hH J 1 hγ hh,
    eventually_ge_atTop (0:ℝ)] with N hN hcost h₁
  intro tₛ htₛ φₛ i c x G hG hn r p hp hm hpr hv k hk ht
  have hi := hp.low
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi h₁ hp.offset q.setup.short
  let F := m.masksAt W φₛ i r (matrixKinetic G hG) (matrixHeat G hG) hn c
  let A := Real.exp (γ*N)+2
  have ha : 0 < A := by unfold A; positivity
  have hw : m.lockedPlaced i r hn hG c R := fun j hj =>
    hstab i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j hj
      (hN i r _ hG hn hp.low hl hb hm rfl hpr j hj)
  have he' : Real.exp (-(β/2*J)*i.length) ≤ Real.exp (-(H+9)*i.length) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) i.length_pos.le)
    exact ((div_lt_iff₀' (half_pos q.beta)).mp hJ).le
  have he₁ := hcost r i.length hi 1 A zero_le_one
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha.le (by rw [pow_one])
  rw [one_mul] at he₁
  refine le_trans (thin_union r hk (supply P) F (Real.exp_pos _).le
    (by positivity) hcount ?_) he₁
  intro j hj u
  exact (m.thinned_row W φₛ i r hn hG hl hb hr hw hv ht (hj.trans_le hk)
    (Nat.lt_of_succ_lt hj) u ha).trans (mul_le_mul_of_nonneg_left he' (by positivity))

theorem segment_spatial_windows (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ (n : ℕ) (C γ₀ : ℝ), 0 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ N : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φₛ m L B N i c x hG hn r
      Start φₛ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, k ≤ r.k →
      (∀ j < k, p.trusted (supply P) j) → Cloud.LocalPrice W φₛ p k κ (H+10) →
      (supply P).real {z | ¬ GoodLayout r
        (m.masksAt W φₛ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k n (Real.exp (γ*N)) C} ≤ 2*Real.exp (-H*N) := by
  obtain ⟨n,_,h⟩ := m.segment_enlarged_past W φ ψ prof hl hb hH hκ
  obtain ⟨γ₁,h₁,ha⟩ := h (2*((n+1)+1))
  obtain ⟨C,γ₂,hC,h₂,hu⟩ := m.segment_thin_law W φ ψ prof hl hb hH
  refine ⟨n,C,min γ₁ γ₂,hC,lt_min h₁ h₂,?_⟩
  intro γ hγ hh
  filter_upwards [ha hγ (le_min_iff.mp hh).1,hu hγ (le_min_iff.mp hh).2] with N hN hN'
  intro tₛ htₛ φₛ i c x G hG hn r p hp hm hd hv k hk ht hc
  have he := hN htₛ hG hn r hp hm hd hv ht hc
  have he' := hN' htₛ hG hn r hp hm hd hv hk ht
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add he he'))
  intro z hz
  exact not_and_or.mp hz

end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedLayoutG : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}



set_option Elab.async false
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem segment_arranged (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ H) :
    ∃ (n : ℕ) (C γ₀ : ℝ), 0 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
    ∀ {s : Gauge W φₛ m B A} {w : Input} {k : ℕ} (h : s.Room w),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → k ≤ (s.lockedSample w.2.1).r.k →
      LockedTests W φₛ (s.lockedSample w.2.1) k κ H →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, Arranged s h k n (Real.exp (γ*A)) C z := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := m.segment_spatial_windows W φ ψ prof (by norm_num : (0:ℝ) ≤ 2+1)
    hb hQ (half_pos hκ)
  refine ⟨n,C,γ₀,hC,hγ₀,?_⟩
  intro γ hγ hγ'
  filter_upwards [h₁ hγ hγ'] with A h₂ tₛ htₛ φₛ s w k g hw hx hk ht
  let p := record s.pos w.2.1
  let hG := matrixCube_of_upper p.symm p.cube
  let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let r := s.mesh w.2.1
  let hr := (s.start w.2.1).good.2.1.1
  have he' := h₂ htₛ (c := p.c) (x := Z) hG hr r (s.start w.2.1)
    (point_mass p.size.length p.mass) (principal s.pos w.2.1 hx s.large)
    (s.locked_regular_sample hx) (k:=k) hk ht.trusted (ht.price hκ le_rfl hk hh)
  obtain ⟨E,hE,he,hb⟩ := m.sampled_layout W φₛ p.i r p.c p.kinetic
    (Readout.reference p) hr k he'
  refine ⟨E,hE,he,?_⟩
  intro z hz
  obtain ⟨F,hF,hF'⟩ := hb z hz
  refine ⟨F,hF,fun l hl => (hF' l hl).trans ?_⟩
  exact frozen_coupled_mask s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) (record_length s.pos w.2.1))
    g hw r (s.mesh_eq w.2.1).2 (s.mesh_eq w.2.1).1 z l (hl.trans_le (hk.trans_eq (s.mesh_eq w.2.1).1))

end Gauge
end Critical.Shield.Method.Vary

end


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedProbesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/- The constants use only the probe localization and gap constants.
They are independent of the radius of the actual compression. -/
open Critical.Shield.Frozen in
theorem shape_frozen_ritz {δ : ℝ} (hδ : 0 < δ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {φ : UnitTorusMollifier} {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ}, j < s.grid.k → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
        Above h.symbol (matrixHeat G hG) → let t := s.grid.t (j+1)
      let r := Real.sqrt t
      2*Real.pi*r ≤ 1 → m.Localized r b K →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (i : Fin (m.probes r).m), let p := (m.probes r).p i x
      ‖p‖ ≤ K ∧ ∀ R : ℝ, Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) t (C*Real.exp (-d*(R/r)))
        (testing R x) Set.univ p := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*δ := mul_pos (by norm_num) hδ
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨C,d,hC,hd',?_⟩
  intro φ β q he m A s w h j hj G hG hb₀ t r hπ hloc z x i p
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have ht : r^2 = t := Real.sq_sqrt (s.grid.pos _).le
  have hp := hloc x i
  refine ⟨(weight_lower hr hu hb x p).trans hp,?_⟩
  intro R
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.frozenStage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.frozen_decay hj z hr ((s.grid.step j hj).1.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost (matrixHeat G hG) r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat hG hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower (matrixHeat G hG) (Screen.form ((h.frozenStage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact hb₀.lower (s.grid.pos _) (h.frozen_gap hj z)
  have hh := hritz hr hu (h.frozenStage j) (restore W z) h.cube (h.frozen_stage_principal j)
    hv (matrixHeat G hG) ha (he ▸ hg) x p hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

def shapeProbeWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (B h K : ℝ) :=
  (4*(max 0 (Room.sensor_exponent q h)+56)+4) /
    (shape_frozen_ritz (W:=W) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose

theorem shapeProbeWidth_eq {r : Plan β} {v : Method r.setup}
    (hδ : q.setup.δ = r.setup.δ) (ha : amplification m = amplification v)
    (hl : q.setup.loss.K = r.setup.loss.K) :
    shapeProbeWidth W q B m.H K = shapeProbeWidth W r B v.H K := by
  have he {δ δ' : ℝ} (hd : 0 < δ) (hd' : 0 < δ') (h₁ : δ = δ') :
      (shape_frozen_ritz (W:=W) (B:=B) hd zero_lt_one K).choose_spec.choose =
      (shape_frozen_ritz (W:=W) (B:=B) hd' zero_lt_one K).choose_spec.choose := by
    subst δ'
    rfl
  unfold shapeProbeWidth
  rw [Room.sensor_exponent_eq m, Room.sensor_exponent_eq v]
  unfold historyExponent
  rw [ha,hl,he q.setup.pos r.setup.pos hδ]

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
variable {θ : ℝ}

theorem shape_given_probes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (B : ℝ)
    {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    let L := (4*(θ+56)+4)/(shape_frozen_ritz (W:=W) (B:=B) q.setup.pos hb K).choose_spec.choose
    ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {j : ℕ} (hj : j < s.grid.k), h.ProbePanel hj D (Real.exp (-θ*A)) := by
  intro L m hm hp k
  let price := shape_frozen_ritz (W:=W) (B:=B) q.setup.pos hb K
  let C := price.choose
  let d := price.choose_spec.choose
  obtain ⟨hC,hd,hh⟩ := price.choose_spec.choose_spec
  obtain ⟨T,hT,ht⟩ := k.uniform_size
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  let D := max T (max K (K/δ))
  refine ⟨D,hT.trans (le_max_left _ _),?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes ((hπ.and hp).and ht) q.setup,eventually_ge_atTop C,
    eventually_ge_atTop ((2+4*(K^2/δ + 1))/δ)] with A hA hC' ha φ s w h j hj z x i f
  obtain ⟨⟨h₁,h₂⟩,h₅⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above h₁ h₂ z x i
  have ht := s.grid.pos (j+1)
  have hc : ‖h.selected hj z‖ ≤ s.grid.t (j+1) / δ :=
    Frozen.Reference.bound h hj z h.frozen_above
  refine ⟨h₃.trans ((le_max_left _ _).trans (le_max_right _ _)),?_,?_,
    C*Real.exp (-d*(m.C*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (j+1))/Real.sqrt (s.grid.t (j+1)))),
    Real.exp (-(θ+56)*A),by positivity,Real.exp_pos _,?_,?_,h₄ _,?_⟩
  · have hu := h₅ i x
    rw [Real.sq_sqrt ht.le] at hu
    exact hu.mono fun y hy => hy.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
  · refine ((h.selected hj z).le_opNorm f).trans ((mul_le_mul_of_nonneg_left h₃
      (norm_nonneg _)).trans ?_)
    have hk : 0 ≤ K := (norm_nonneg _).trans h₃
    refine (mul_le_mul_of_nonneg_right hc hk).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) ht.le
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hθ]) s.pos.le)
  · exact entry_radius (by linarith only [s.large]) (Real.sqrt_pos.mpr ht)
      (s.grid.unit _ hj) hθ hd hC hC' hm
  · exact entry_bound s.pos (s.grid.unit _ hj) h₃ ha

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedSpatial_spatialFourthSlackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {γ T : ℝ} {n : ℕ}

theorem segment_sufficient (m : Method q.setup) (hg : 0 < γ) (hg' : γ < β) (C : ℝ) (n : ℕ) :
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input}, s.Room w → A ≤ -w.1 →
      let D := Real.exp (γ*(-w.1))
      16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2 ≤ D^2*Real.exp (-γ*A) ∧
      (∀ j < s.grid.k, D*Real.sqrt (s.grid.t (j+1)) ≤ 1/2) ∧
      (↑(n+1+1:ℕ):ℝ)*rangeFactor s ≤ D^2+1 := by
  let k := (↑(n+1+1:ℕ):ℝ)
  filter_upwards [eventual_square (16*Real.sqrt C*(m.C+5)^2) hg,
    PlaneCost.eventual_linear (k*(m.C+4)) hg, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*γ+Real.log 2)/(β-γ))] with A he hk h₁ ha φ s w h hA
  have hl := m.size
  have hw : 0 ≤ A := zero_le_one.trans h₁
  have he' : Real.exp (γ*A) ≤ Real.exp (γ*(-w.1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA hg.le)
  have hc : m.C*(⌊A⌋₊:ℝ) ≤ m.C*A := mul_le_mul_of_nonneg_left (Nat.floor_le hw) hl.le
  refine ⟨?_,?_,?_⟩
  · have hh : m.C*(⌊A⌋₊:ℝ)+5 ≤ (m.C+5)*A := by linarith only [hc,h₁]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      (by positivity)).trans ?_
    rw [mul_assoc (16*Real.sqrt C) ((m.C+5)^2) (A^2),← mul_pow] at he
    refine he.trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hA hg.le]
  · intro j hj
    have hu : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp (-(β*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(s.grid.last _ hj).trans_eq ?_⟩
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,one_div,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_neg,Real.exp_le_exp]
    linarith only [(div_le_iff₀ (sub_pos.mpr hg')).mp ha,mul_le_mul_of_nonneg_left h.hi hg.le]
  · have hh : rangeFactor s ≤ (m.C+4)*A := by unfold rangeFactor; linarith only [hc,h₁]
    rw [mul_assoc] at hk
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans (hk.trans
      (he'.trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))))
    exact le_self_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hg.le (hw.trans hA))) (by decide)

end Room
end Gauge
end Critical.Shield.Method.Vary

end
