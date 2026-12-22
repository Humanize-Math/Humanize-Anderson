import PaperAlignment.EarlierNearUnified
import PaperAlignment.EarlierTrueTable
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

open Alarm.OffBall Alarm.Selection

set_option Elab.async false
theorem SensorSetup.width_gradient {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ θ : ℝ}, 0 < δ → 0 < θ →
    ∃ κ > (0:ℝ), ∀ M : ℝ, ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      d.room.self_of_nhds.data.i.ε * φ.radius ≤ Real.exp y →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        d.MotionGradient e (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) κ (x.2.1*N^δ) ∧
        ∀ (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
          ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  filter_upwards [SensorSetup.earlier_paid g hsc hB family hT hh hδ hβ hgauge,
    Room.joint_gradient g hB family hT hh hδ hβ] with R hp hg
  filter_upwards [hp,hg] with J hp hg
  intro δ θ hδ hθ
  obtain ⟨κ,hk,hg⟩ := hg hδ
  refine ⟨κ,hk,?_⟩
  intro M
  filter_upwards [hp hθ M,hg] with N hp hg
  refine ⟨hp.1,?_⟩
  intro A x s d hw hx hq hrun y e hy hi hφ
  let h := d.room.self_of_nhds
  obtain ⟨E,hE,hE',ha⟩ := hg d.fit.low d.fit.high h e hy hw hx hrun hφ
  refine ⟨E,hE,hE',?_,?_⟩
  · have hb := (ae_restrict_iff' (h.safe_meas e.bound)).mp
      (ha _ (Nat.lt_succ_of_le hi))
    filter_upwards [hb] with z hz hz'
    exact hz hz'.1 hz'.2
  intro X H hX j hj r hr b i
  exact hp.2 d hw hx hq hrun X hX hj hr b i

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

open Alarm.OffBall Alarm.Selection


variable {K₀ : ℝ}

set_option Elab.async false
theorem SensorSetup.width_unified {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ γ ≤ κ ∧ ∀ M : ℝ, ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      d.room.self_of_nhds.data.i.ε * φ.radius ≤ Real.exp y →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        d.MotionGradient e (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) κ (x.2.1*N^(1:ℝ)) ∧
        d.MotionTwin e (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) γ K₀ ∧
        ∀ (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
          ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  obtain ⟨ρ,hρ,hrate⟩ := Room.motion_rates W φ m B family K K₀ hK
  filter_upwards [SensorSetup.width_gradient g hsc hB family hT hh hδ hβ hgauge,
    ht.eventually (Room.earlier_records g hB family hT hh hδ hβ)] with R hp hg
  filter_upwards [hp,ht.eventually hg] with J hp hg
  intro θ hθ
  obtain ⟨κ,hk,hp⟩ := hp (by unfold motionExponent; norm_num : 0 < motionExponent) hθ
  have ht' : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨n,c₁,c,C,γ,hc₁,hc,hC,hγ,hγ',hm,hγm,hrec⟩ :=
    hg ht' (by norm_num) (lt_min hρ hk)
  let ξ := max 0 (historyExponent m+22)
  have hξ : 22 ≤ ξ := (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  have hξ' : 6*(K₀+2) ≤ ξ-21 := by
    linarith only [hK',show historyExponent m+22 ≤ ξ from le_max_right _ _]
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hrec.and (hrate n hc₁ hc hC hξ hξ' hγ
    (hγ'.trans (min_le_left _ _)) hm hγm ht' le_rfl (by norm_num : (16:ℝ)*(1/64) ≤ 1/4)))
  refine ⟨κ,γ,hk,hγ,hγ'.trans (min_le_right _ _),?_⟩
  intro M
  filter_upwards [hp M,eventually_ge_atTop (2:ℝ),eventually_ge_atTop T] with N hp hN hT
  refine ⟨hp.1,?_⟩
  intro A x s d hw hx hq hrun y e hy hi hφ
  let h := d.room.self_of_nhds
  let f := MarkSite.ofShot hB e hy
  have hs : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hw.2.2
    rwa [neg_neg] at hu
  obtain ⟨hrec,hrate⟩ := hT' A (hT.trans d.fit.low)
  obtain ⟨E,hE,hE',ha,hb⟩ := hp.2 d hw hx hq hrun e hy hi hφ
  obtain ⟨F,hF,hF',hf⟩ := hrec h f hy hs hrun
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hE' hF').trans_eq (two_mul _).symm),?_,?_,?_⟩
  · exact d.earlier_gradient_mono e hx.le ha fun _ hz => ⟨hz.1,fun k => hz.2 (.inl k)⟩
  · exact d.earlier_motion_merge e hB hy hN hx hk ha (hf _ (Nat.lt_succ_of_le hi)) (hrate h f hy hs)
  intro X H hX j hj r hr b i
  exact hb X hX hj hr b i

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

set_option Elab.async false
theorem width_bound_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K₂ : ℝ) (n : ℕ) :
    ∃ g : TrueRule q, ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k i : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
      (hi : i ≤ k) (X : TangentV) {y : ℝ} (e : s.Shot y),
      Real.exp y ≤ Tangent.Radii.radius N A θ k →
      level s N θ i ≤ s.grid.firstFace y → d.ThermalReserve 256 →
      4*(d.site (hi.trans hk)).S ≤ (d.point e).S →
      (d.point e).S/(d.site (hi.trans hk)).S ≤ A^n →
      let r := Real.exp y
      let C := pulsePrice (d.point e).S (d.site (hi.trans hk)).S (g.L*A^2) A g.κ
      Alarm.Thermal.Slender y ∧ C*(2*A^25+5)^4 * (2*(A^2*(A^2*r)))^4 ≤ A^(n*5+127) ∧
      ∃ (H : d.Panel (hi.trans hk) X) (Y : (ℕ → Ω) → ℝ),
        Bound ν₀ 256 Y (Real.exp (-K₂*A)) ∧ ∀ᵐ z ∂ν₀,
        z ∈ d.room.self_of_nhds.safe (level s N θ i) →
        ∀ (x : UnitTorus) (p : UnitTorus × UnitTorus),
        dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ t ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant z t
          (A^2*r) (2*((d.site (hi.trans hk)).S/16)) (level s N θ i) (s.grid.firstFace y)) →
        ‖d.pointOld e (hi.trans hk) X z p‖ ≤ scaling w A (Tangent.Radii.radius N A θ 0) X *
          (C * H.sum x r g.κ z + Y z) := by
  obtain ⟨g⟩ := true_rule q
  refine ⟨g,?_⟩
  intro M
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((true_rates n g.hκ g.hγ g.L (historyExponent m) K₂).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (7:ℝ),eventually_ge_atTop (M+1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hM hN A θ s w d k i hk hi X y e hkm ht hres hb hratio r C
  have hA := s.pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  obtain ⟨hl',_,_⟩ := d.restart_cube hk ha (hM.trans d.fit.low) he
  have hl : Alarm.Thermal.Slender y := by
    unfold Alarm.Thermal.Slender at hl'
    rw [Real.exp_log (d.fit.pos hk)] at hl'
    exact ⟨hkm.trans hl'.1,(mul_le_mul_of_nonneg_left hkm (by positivity)).trans hl'.2⟩
  have ha' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le hl.1
  have hi' := d.restart_floor (hi.trans hk) hN
  obtain ⟨hp,hv⟩ := hc (d.point_time e) ha' hi' hratio
  let a := d.point e
  let b := d.site (hi.trans hk)
  let L := pulseLoss a.S b.S (g.L*A^2) A g.γ
  have h₁ := a.positive
  have h₂ := b.positive
  have hL : 0 ≤ L := by unfold L pulseLoss; positivity
  obtain ⟨H⟩ := d.panel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.operator_envelope hres (by decide) (hi.trans hk) X hf
  refine ⟨hl,hp,H,_,(hZ.norm.scale L).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hL]
    exact hv
  filter_upwards [H.true_bill g (by linarith only [ha]),hz] with z hq hz' hsafe
  exact hq hsafe _ hz' y e ht hl hb


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


variable {Z K₂ y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus

set_option Elab.async false
theorem width_table (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K₂ θ Z : ℝ)
    (n : ℕ) (hZ : 30 ≤ Z) :
    ∃ g : TrueRule q, ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ X : TangentV, ∃ e : s.Shot y, Nonempty (d.TrueTable hk e X Z n g K₂) := by
  obtain ⟨g,hg⟩ := width_bound_rate W φ m B (K₂+1) (largePower θ (chosenPower Z) (2*n)*2)
  refine ⟨g,?_⟩
  intro M
  filter_upwards [hg M,eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ)] with N h hA hv A C y s w d k hk hr hres hl hu hs X
  have ha := hA.trans d.fit.low
  obtain ⟨e,hl',_⟩ := d.shot_between hk hl hu
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a ≤ k := candidate_le _
  have ht (a : I) := candidate_range d.fit hr hk ha hl hu hs a
  have hq (a : I) := d.point_ratios ((hi a).trans hk.le) e ha hZ (ht a).1 (ht a).2.1
  have hh (a : I) := h d hk ((hi a).trans k.le_succ) X e hu
    ((d.level_le hk.le (hi a) hr).trans hl') hres (hq a).1 (hq a).2
  choose H Y hY he using fun a => (hh a).2.2
  obtain ⟨T,hT,hb⟩ := pack_errors (hv.trans d.fit.low) hY
  refine ⟨e,⟨⟨(hh ⟨0,by omega⟩).1,H,T,hT,fun a => (hh a).2.1,?_⟩⟩⟩
  filter_upwards [ae_all_iff.mpr he] with z hz a i hi' r C' hn x p hp hp' ht'
  exact (hz a hn x p hp hp' ht').trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hb z a)) (Shot.factor_pos A _ w.2.1.2.1 X).le)


end Board
end Gauge
end Critical.Shield.Method.Vary
end

