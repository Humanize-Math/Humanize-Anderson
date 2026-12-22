import PaperAlignment.ShapeMovedEnergy
import Critical.SpatialFourthMarked
import PaperAlignment.ShapeMovedSpatial
import Critical.TangentQuarticPlate
import PaperAlignment.ShapeMovedJoint
import PaperAlignment.ShapeSolveLedgerDual
import PaperAlignment.ShapeDriftControl
import Critical.TangentQuarticSlope
import Critical.MeterSensorSignals
import PaperAlignment.ShapeMovedJointInputs
import PaperAlignment.ShapeMovedJointPlate
import Critical.SpatialRestartClean
import PaperAlignment.ShapeJumpHeat
import Critical.TangentThermalSlotPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveActivityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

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

namespace Room

variable (h : s.Room w)
local instance solveActivitySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveActivityBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {κ Q ℋ : ℝ}

theorem shape_early_activity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ ℋ) :
    ∃ (n : ℕ) (γ₀ : ℝ), 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    let χ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
    ∀ {s : Gauge W χ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W χ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
      LockedTests W χ (v.lockedSample w.2.1) k κ ℋ →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, h.ActivePrefix z k n (Real.exp (γ*(-w.1))^2) (Real.exp (-γ*A)) := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := segment_arranged (J:=J) W φ ψ m prof hb hκ hQ hh
  refine ⟨n+1,min γ₀ (β/2),lt_min hγ₀ (half_pos q.beta),?_⟩
  intro γ hγ he
  obtain ⟨he,hg⟩ := le_min_iff.mp he
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h₁ hγ he)
  filter_upwards [eventually_ge_atTop M,segment_sufficient (W:=W) (B:=B) m hγ
    (hg.trans_lt (half_lt_self q.beta)) C n] with A ha hu
  intro tₛ htₛ χ s w h v k hk hl hf ht hx hv
  obtain ⟨E,hE,hp,hy⟩ := hM (-w.1) (ha.trans hl) htₛ (h.aligned v hf) rfl hx
    (early_times v hl hf hk ht).1 hv
  refine ⟨E,hE,hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hQ))) (by norm_num)),?_⟩
  exact fun z hz => h.aligned_support v hl hf hk ht (hy z hz) hC (hu h hl)

end Room
end Gauge
end Critical.Shield.Method.Vary



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveDualRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {ε Y : ℝ}
theorem shape_dual_record (hc : Spatial.Deep.SegmentSoftJoint ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) (hη : 0 < η) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.DualPanel hj z M (Real.exp (M^ε)) (Real.exp (η*M)) F := by
  filter_upwards [hc hU hε hη] with M hm
  intro A tₛ htₛ s w h j hj F hF h₁ hn hp he
  obtain ⟨a,t,hM,he,hτ,ht,ha,hf,hs,hn'⟩ := he
  obtain ⟨E,hE,hu,hv⟩ := hm htₛ hM ha hf hs hn'
  obtain ⟨E',hE',hu',hv'⟩ := h.layer_fibres j hE
  refine ⟨E',hE',hu'.trans hu,?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hv' z hz
  have hh := hv u hu (Frozen.cube (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    q.setup.small) (h.selected hj z)
  rw [hτ,ht,he,hu'] at hh
  have hh' := hh (Frozen.Reference.inverse h hj z h.frozen_above)
  have hM' : 0 ≤ M := by linarith only [hn,h₁]
  refine ⟨⟨hn,h₁,hF,?_⟩,?_,Real.one_le_exp_iff.mpr (by positivity)⟩
  · intro x l
    obtain ⟨hw,hq,hw',e,r,he',hr,hr',hh'',hx,hb⟩ := hp z x l
    exact ⟨e,r,⟨he',hr,hr',hh'',hx,(hh' _ hw' hw hq).2⟩,hb⟩
  · intro x l
    obtain ⟨hw,hq,hw',_⟩ := hp z x l
    exact (hh' _ hw' hw hq).1

theorem shape_dual_prefix (hc : Spatial.Deep.SegmentSoftJoint ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) (hη : 0 < η) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, 0 ≤ F → A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z M (Real.exp (M^ε)) (Real.exp (η*M)) F := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (shape_dual_record hc hε hη hU)
  filter_upwards [eventually_ge_atTop M₀,eventually_ge_atTop (q.setup.loss.K+1)]
    with A ha ha' tₛ htₛ s w h k hk F M hF hM hp hu
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hb (j : Fin k) := hm M (ha.trans hM) htₛ h (j.isLt.trans_le hk) hF hn
    ((Nat.floor_le s.pos.le).trans hM) (hp _ _) (hu j j.isLt)
  choose E he hw hh using hb
  refine ⟨⋃ j, E j,MeasurableSet.iUnion he,?_,?_⟩
  · have h₁ : (k : ℝ) ≤ Real.exp (2*A) := by
      rw [two_mul,Real.exp_add]
      have hp := Real.add_one_le_exp A
      have hh := q.setup.loss.pos
      refine le_trans (b:=(s.grid.k:ℝ)) (by exact_mod_cast hk) (s.grid.count.trans ?_)
      exact mul_le_mul (by linarith only [ha',hp]) (by linarith only [hp]) s.pos.le (Real.exp_pos _).le
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => hw j)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ζ₀.property s.pos.le,
      mul_le_mul_of_nonneg_left hM (Spatial.Deep.depth_pos ζ₀).le]
  · intro z hz j hj
    exact hh ⟨j,hj⟩ z (fun he => hz (mem_iUnion.mpr ⟨⟨j,hj⟩,he⟩))

theorem shape_dual_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (K : ℝ)
    (hm : shapeProbeWidth W q B m.H K ≤ m.C)
    (hp : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hsc : SegmentJointChain ζ₀ W φ ψ m B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
        (h : s.Room w), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        ∀ {k}, k ≤ s.grid.k → s.grid.logPoint k ≤ -A/100 →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
            (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
          ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.frozenSafe k → h.EnergyBound π k (Real.exp (A^η)) z := by
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) hf hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hin] with R hr
  intro J η hη hη'
  obtain ⟨e,he⟩ := hpeel J (6*(2*R))
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  let θ := max 0 (sensor_exponent q m.H)
  have hc' : historyExponent m + 22 ≤ θ := (sensor_exponent_eq m).ge.trans (le_max_right _ _)
  obtain ⟨U,hU,hu'⟩ := shape_given_probes W q B zero_lt_one K (le_max_left 0 (sensor_exponent q m.H)) hm hp hf
  obtain ⟨n,γ₀,hγ₀,ha⟩ := shape_early_activity (J:=J) W φ ψ m hf.profiles hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost
  let γ := min η (γ₀/2)
  have hg : 0 < γ := lt_min hη (half_pos hγ₀)
  have huu : 2*γ ≤ γ₀ := by linarith only [show γ ≤ γ₀/2 from min_le_right _ _]
  filter_upwards [hr J (6*(2*R)) le_rfl,hp',hu',
    shape_dual_prefix (hsc J (6*(2*R))) (half_pos (half_pos hη)) (by positivity : 0 < γ/4/2) hU,
    ha hg (by linarith only [hg,huu]),ha (show 0 < 2*γ by positivity) huu,
    Method.meshes hp q.setup,shape_dual_ledger (W:=W) (B:=B) φ ψ m K hη hη' hg hc' n,
    eventually_ge_atTop (4:ℝ)]
    with A hi ht hp₀ hpan hact hact' hmesh hc₀ h₃ tₛ htₛ s w h hw hx hv k hk hy
  subst A
  have hlen := s.at_length w.2.1
  have hh := s.valid hx
  have hβ : s.grid.logPoint k < -β*(-w.1) := by
    linarith only [hy,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  obtain ⟨hl,he,hg'⟩ := h.lockedTests_of_same rfl hk hβ
  rw [s.rolling_at_base] at hv
  obtain ⟨h₁,h₂⟩ := ht htₛ hlen hh (hi htₛ _ hlen hh) hv hl (he.trans_le hy)
  obtain ⟨E,hE,hp',ha'⟩ := hpan htₛ h hk (Real.exp_pos _).le le_rfl
    (fun _ hj => hp₀ h hj)
    (h.capped_at_same rfl hk hβ h₂)
  obtain ⟨F,hF,hv,hz⟩ := hact htₛ h s hk le_rfl rfl hβ hx (hg' h₁)
  obtain ⟨G,hG,hg₀,hz'⟩ := hact' htₛ h s hk le_rfl rfl hβ hx (hg' h₁)
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ zero_lt_one y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨E ∪ (F ∪ G),hE.union (hF.union hG),
    (measureReal_union_le _ _).trans ((add_le_add hp'
      ((measureReal_union_le _ _).trans (add_le_add hv hg₀))).trans ?_),?_⟩
  · have hh : 1+(2+2) ≤ Real.exp (ζ₀.val*(-w.1)) := by
      linarith only [h₃,Real.add_one_le_exp (ζ₀.val*(-w.1)),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    rw [← add_mul,← one_add_mul]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  intro H _ _ π hπ
  have hq : 1 ≤ Real.exp (2*γ*(-w.1))^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) s.pos.le))
  filter_upwards [hc₀ (v:=⟨tₛ,htₛ⟩) h le_rfl hk hK hq π hπ] with z hw
  intro hnot hx
  have hs := h.dual_merge_prefix hk (by linarith only [h₃]) le_rfl hg (half_pos hη)
    (hz' z (fun he => hnot (.inr (.inr he)))) (hz z (fun he => hnot (.inr (.inl he))))
    (ha' z (fun he => hnot (.inl he)))
  exact hw (h.frozenSafe_good hx) hs.active hs.panels

end Room
end Gauge
end Critical.Shield.Method.Vary
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeQuarticSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records d.room.self_of_nhds (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance shapeQuarticSlopeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeQuarticSlopeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

/-- The subexponential fourth-moment estimate gives every earlier response
needed in the quiet comparison. The exceptional set can depend on the pair
of observation points and on the earlier index. -/
theorem shape_mid_power (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hK : shapeProbeWidth W q B m.H K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/100000000 → ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {N M : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (d : Board s w N θ M),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        ∀ i : ℕ, d.PulseSlope i (frozenExponent q m.H K) := by
  obtain ⟨he,hsoft⟩ := Room.segment_joint_inputs W φ ψ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  have hw := Room.segment_joint_heat_on_plate W φ ψ m hB family hsoft hT hh hδ hβ
  have hv' := Room.shape_dual_plate W φ ψ m hB K hK hloc family he hsoft hT hh hδ hβ
  filter_upwards [hw,hv'] with R hw hv J θ hθ hθ'
  have hη : 0 < θ/8 := by positivity
  filter_upwards [hw J hη pulse_const_nonneg,hv J hη (by linarith only [hθ']),
    dual_line_price q hθ] with A hw hv hcost
  intro tₛ htₛ N M s w d hw₀ hP hThrough i hi p
  have hs : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B :=
    sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B
  let a := d.site hi
  have hℓ := (d.level_open hi).le
  have ht := (s.scheduled d.fit d.small hi).arc
  have ht' := d.radius_upper hi
  have he' := ht.1.trans ht'
  obtain ⟨E,hE,hm,hy⟩ := hw htₛ d.room.self_of_nhds hℓ ht hw₀ hP ht' hThrough
  obtain ⟨F,hF,hf,hp⟩ := hv htₛ d.room.self_of_nhds hw₀ hP hThrough hℓ he'
  obtain ⟨_,hs,hn⟩ := hs d.room.self_of_nhds hℓ
  have hY : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hm hf).trans (clip_pulse_pair hY (by linarith only [s.large]))),?_⟩
  have ha := s.pos
  have hr : 1 ≤ Real.exp (A^(θ/8)) := Real.one_le_exp_iff.mpr (by positivity)
  have hq := hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)
  filter_upwards [ae_restrict_mem (d.room.self_of_nhds.safe_meas hℓ),ae_restrict_of_ae hq] with z hz hz' hnot
  rw [hs] at hz'
  have hu : a.S ≤ 1 := d.room.self_of_nhds.observation_time hℓ ht
  exact (d.dual_line_bound a p z (hz' (fun h => hnot (.inr h)) hz) hu hr
    (zero_le_one.trans hr) (hy z (fun h => hnot (.inl h))) (hn _ z)).trans
    (div_le_div_of_nonneg_right (hcost ((Nat.cast_le.mpr hℓ).trans s.grid.count))
      (pow_nonneg a.positive.le _))

end Board
end Gauge
end Critical.Shield.Method.Vary


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeArcRevenueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records d.room.self_of_nhds (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance shapeArcRevenueSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeArcRevenueBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

theorem shape_arcPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hK : shapeProbeWidth W q B m.H K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {N M θ : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (d : Board s w N θ M),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        d.ArcPrices (historyExponent m+52) := by
  let ζ₀ := plateDepth (frozenExponent q m.H K)
  obtain ⟨he,hsoft⟩ := Room.segment_joint_inputs W φ ψ m hB family
    (ζ₀:=ζ₀) hc hT hh hδ hβ
  have hw := Room.shape_heat W φ ψ m hB family (ζ₀:=ζ₀) he hT hh hδ hβ
  have hv' := Room.shape_dual_plate W φ ψ m hB K hK hloc family he hsoft hT hh hδ hβ
  have hd : (depthFor (historyExponent m+52)).val ≤ ζ₀.val := by
    have hh := historyExponent_nonneg m
    dsimp only [depthFor,ζ₀]
    rw [abs_of_nonneg (by positivity : 0 ≤ historyExponent m+52)]
    linarith only [depth_price m K,hh]
  filter_upwards [hw,hv'] with R hw hv J
  filter_upwards [hw J (by norm_num : (0:ℝ)<1/16000) heat_const_nonneg,
    hv J (by norm_num : (0:ℝ)<1/2) (by norm_num), eventually_ge_atTop (16000^2:ℝ)]
    with A hw hv hA tₛ htₛ N M θ s w d hw₀ hP hThrough l hℓ t ht ht'
  obtain ⟨E,hE,hm,hy⟩ := hw htₛ d.room.self_of_nhds hℓ ht hw₀ hP ht' hThrough
  obtain ⟨F,hF,hf,hp⟩ := hv htₛ d.room.self_of_nhds hw₀ hP hThrough hℓ (ht.1.trans ht')
  have hs : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B :=
    sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B
  refine d.active_event hℓ ht hs hE hF (hm.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) s.pos.le))) (hf.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) s.pos.le))) hy ?_
  have hS : Real.exp (A^(1/2:ℝ)) ≤ silentSize A := by
    rw [silentSize,Real.exp_le_exp,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) s.pos.le,
      by nlinarith only [mul_le_mul_of_nonneg_right hA s.pos.le]⟩
  filter_upwards [hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)] with z hz
  intro he' hs' u hu
  obtain ⟨ha,hb,hc'⟩ := hz he' hs' u hu
  exact ⟨ha,fun i hi => (hb i hi).trans (mul_le_mul_of_nonneg_right hS (s.grid.pos _).le),hc'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
