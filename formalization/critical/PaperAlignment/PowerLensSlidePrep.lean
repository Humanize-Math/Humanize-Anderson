import PaperAlignment.PowerLensSlideMoney

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactLawPrep : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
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
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

/-- Whole-law transport-order estimate upon restricting true old entries to
    any polynomial union of later scale events. The exponents of separation
    and of the requested inverse power may be chosen after the calibration. -/
theorem sliding_T_supp_early_rows (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
    ∃ γ > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a v o : ℕ, ∀ M₀ : ℝ,
      ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {x₀ : State}
        (d : Board s (-A,x₀,0) N θ M),
        |M| ≤ M₀ → Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let D := trialInput x₀.2.1 ⌊A⌋₊ x
          d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D) ∧
          d.AllCellOrders X 128 (Real.exp (c*A)*D) ∧ d.ShortTailOrders hσ X 128 D γ c ∧
          d.SlidingLensEarlyControl hσ X D a v o := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  refine ⟨p,historyExponent (p.base φ)+62,by linarith only [historyExponent_nonneg (p.base φ)],?_⟩
  let c := historyExponent (p.base φ)+62
  have hc₀ : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg (p.base φ)]
  filter_upwards [Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ),
    sliding_gate_small_ready W φ p.positive p.tiny (256*(c+4))] with B hg hb hgates
  intro l
  filter_upwards [Trajectory.Chart.calibrated_heat φ W p FixedMass.talenti_sharp_sobolev_four
    le_rfl hb l] with i hi
  intro m
  have hc := hi.1
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hM := hg (p.heatSeed φ W B) m hc.step
  obtain ⟨family⟩ := hc.family
  obtain ⟨γ,hγ,htr⟩ := crude_exact_rates hσ uσ W φ m B family hh
  have hprice : historyExponent m = historyExponent (p.base φ) := p.candidate_history φ W B l i
  rw [hprice] at htr
  refine ⟨hM,γ,hγ,?_⟩
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht'.eventually (hgates m family hh hc.gap.le)] with R hgates
  filter_upwards [ht'.eventually hgates] with J hgates
  intro a v o M₀
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((contact_price_ready a (v+o) hc₀ hγ).and
    (hgates (128*((a:ℝ)+(↑(v+o):ℝ)+3))))
  filter_upwards [htr M₀,eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N he ht hn
  intro A θ M C s x₀ d hM₀ hreg hx hrun a₁ b₁ ha hb₁ x X D
  obtain ⟨hr,hgo⟩ := hT A (ht.trans d.fit.low)
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  obtain ⟨hp,hcell,hsep⟩ := he d hM₀ hreg hw hg hq ha hb₁ x
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right
    (hp (Nat.zero_le _) (Nat.zero_le _) (s.grid.arc_left 0)).1.1 (Real.exp_pos _)
  exact ⟨hp,hcell,hsep,d.sliding_lens_early_control hσ uσ hr hd hp hsep (hgo d hx hrun) hreg hn⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactCellLawPrep : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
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
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

/-- Whole-law transport-order estimate upon restricting the true cell velocities to
    any polynomial union of later scale events. The exponents of separation
    and of the requested inverse power may be chosen after the calibration. -/
theorem sliding_T_supp_cell_motion (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
    ∃ γ > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a v o : ℕ, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {x₀ : State}
        (d : Board s (-A,x₀,0) N θ M),
        Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let D := trialInput x₀.2.1 ⌊A⌋₊ x
          d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D) ∧
          d.AllCellOrders X 128 (Real.exp (c*A)*D) ∧ d.ShortTailOrders hσ X 128 D γ c ∧
          d.SlidingLensMotionCut hσ X D a v o := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  refine ⟨p,historyExponent (p.base φ)+62,by linarith only [historyExponent_nonneg (p.base φ)],?_⟩
  let c := historyExponent (p.base φ)+62
  have hc₀ : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg (p.base φ)]
  filter_upwards [Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ),
    sliding_gate_small_ready W φ p.positive p.tiny (256*(c+4)),p.sensorSetup φ W] with B hg hb hgates hs
  intro l
  filter_upwards [Trajectory.Chart.calibrated_heat φ W p FixedMass.talenti_sharp_sobolev_four
    le_rfl hb l] with i hi
  intro m
  have hc := hi.1
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hM := hg (p.heatSeed φ W B) m hc.step
  obtain ⟨family⟩ := hc.family
  obtain ⟨γ,hγ,htr⟩ := crude_exact_rates hσ uσ W φ m B family hh
  have hprice : historyExponent m = historyExponent (p.base φ) := p.candidate_history φ W B l i
  rw [hprice] at htr
  refine ⟨hM,γ,hγ,?_⟩
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hm := (hs l i).trial_earlier_paid hc.screens hb family
    FixedMass.talenti_sharp_sobolev_four hh hc.gap.le p.tiny hM
  filter_upwards [ht'.eventually (hgates m family hh hc.gap.le),hm] with R hgates hm
  filter_upwards [ht'.eventually hgates,hm] with J hgates hm
  intro a v o θ hθ M
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((contact_price_ready (3*a+8) (v+o) hc₀ hγ).and
    (hgates (128*((↑(3*a+8):ℝ)+(↑(v+o):ℝ)+3))))
  filter_upwards [htr |M|,hm hθ M,eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N he hm ht hn
  intro A C s x₀ d hreg hx hrun a₁ b₁ ha hb₁ x X D
  obtain ⟨hr,hgo⟩ := hT A (ht.trans d.fit.low)
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  obtain ⟨hp,hcell,hsep⟩ := he d le_rfl hreg hw hg hq ha hb₁ x
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right
    (hp (Nat.zero_le _) (Nat.zero_le _) (s.grid.arc_left 0)).1.1 (Real.exp_pos _)
  have htrial := d.trial_budget_floor hw hreg hg hq ha hb₁
    (by linarith only [s.large,Nat.lt_floor_add_one A]) (Nat.floor_le s.pos.le) x
  have hg' : 1 ≤ A*x₀.2.1 := by
    have hu : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr
      ⟨s.pos.le,le_self_pow₀ (by linarith only [s.large]) (by decide)⟩
    exact (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans
      (hx.strength.1.trans ((mul_le_mul_of_nonneg_left hu hg.le).trans_eq (mul_comm _ _)))
  refine ⟨hp,hcell,hsep,d.sliding_lens_motion_cut hσ uσ hreg hn hm.1 hr hd hg hg' hp hcell ?_
    (hgo d hx hrun)⟩
  intro j hj r hr b l
  exact hm.2 d hw hg hq hrun X htrial hj hr b l

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingImmediateJointPrep : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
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
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

/-- Whole-law transport-order estimate upon restricting the observed motion to
    any polynomial union of later scale events. The exponents of separation
    and of the requested inverse power may be chosen after the calibration. -/
theorem sliding_T_supp_joint_motions (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
    ∃ γ > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a v o : ℕ, ∀ {θ : ℝ}, 0 < θ →
      ∃ κ > (0:ℝ), ∀ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {x₀ : State}
        (d : Board s (-A,x₀,0) N θ M),
        Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∀ {y : ℝ} (e : s.Shot y), y ≤ -β*A →
        s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
        Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
        ∃ E, MeasurableSet E ∧
          (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent (p.heatSeed φ W B) m.H (p.weightBound φ)*A))) ∧
          packing (κ/2) ≤ A ∧
          d.MildMotionGradient e hσ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ)
            κ (x₀.2.1*N^(1:ℝ)) ∧
          (∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.SlidingGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l)) ∧
        ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let D := trialInput x₀.2.1 ⌊A⌋₊ x
          d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D) ∧
          d.AllCellOrders X 128 (Real.exp (c*A)*D) ∧ d.ShortTailOrders hσ X 128 D γ c ∧
          d.SlidingLensMotionObserved hσ X D a v o e κ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [sliding_T_supp_cell_motion hσ uσ W φ] with β hp
  obtain ⟨p,c,hc,hp⟩ := hp
  refine ⟨p,c,hc,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ),p.sensorSetup φ W,
    sliding_gate_small_ready W φ p.positive p.tiny 1] with B hp hb hs hg
  intro l
  filter_upwards [hp l,Trajectory.Chart.calibrated_heat φ W p FixedMass.talenti_sharp_sobolev_four
    le_rfl hb l] with i hp hi
  intro m
  have hh : 103 < m.H := by unfold m; rw [hi.1.score]; norm_num
  obtain ⟨family⟩ := hi.1.family
  obtain ⟨hM,γ,hγ,hp⟩ := hp
  refine ⟨hM,γ,hγ,?_⟩
  have hgrad := SensorSetup.mild_gradient hσ uσ (hs l i) hi.1.screens hb family
    FixedMass.talenti_sharp_sobolev_four hh hi.1.gap.le p.tiny hM
  have h₂ : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hp,hgrad,h₂.eventually (hg m family hh hi.1.gap.le)] with R hp hgrad hg
  filter_upwards [hp,hgrad,h₂.eventually hg] with J hp hgrad hg
  intro a v o θ hθ
  obtain ⟨κ,hκ,hgrad⟩ := hgrad zero_lt_one hθ
  refine ⟨κ,hκ,?_⟩
  intro M
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hg 1)
  filter_upwards [hp a (v+2+(2*a+1)) o hθ M,hgrad M,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (packing (κ/2)),eventually_ge_atTop (2*(16*|M|+2)),eventually_ge_atTop U,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually
      (eventually_ge_atTop (2*φ.radius))] with N hp hgrad hN hk hw hu hφ
  intro A C s x₀ d hreg hx hrun y e hy hi hr
  obtain ⟨hw',hg,hq⟩ := d.earlier_board_strength hx
  obtain ⟨E,hE,hE',ha,_⟩ := hgrad.2 d hw' hg hq hrun e hy hi (d.earlier_initial_padding hw' hφ hr)
  refine ⟨E,hE,hE',hk.trans d.fit.low,ha,?_,?_⟩
  · intro ι I T hT
    exact MeasurableSet.biUnion I.countable_toSet (fun l hl =>
      (hU A (hu.trans d.fit.low) d hx hrun y hy (hT l hl)).1)
  intro a₁ b₁ ha' hb' x X D
  obtain ⟨hp₀,hc₀,ht₀,hcut⟩ := hp d hreg hx hrun ha' hb' x
  have ht : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.positive.le) s.pos.le))
  have hg' : x₀.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  have hn := zero_lt_one.trans d.fit.positive
  refine ⟨hp₀,hc₀,ht₀,d.sliding_lens_motion_observed hσ e hreg hw hN hy ht hκ
    (hk.trans d.fit.low) (mul_nonneg hg.le (Real.rpow_nonneg hn.le _)) ?_
    ((d.room.self_of_nhds.safe_meas e.bound).inter hE.compl) ha hcut⟩
  rw [Real.rpow_one]
  exact (mul_le_of_le_one_left hn.le hg').trans d.fit.low


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingOpeningReadyPrep : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option Elab.async false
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
open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}
namespace Board
open Alarm.OffBall Alarm.Selection FlatBoard Tangent.Match


variable [HeatRatio]
open Shot Rings

theorem sliding_opening_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup) {K u : ℝ}
      (g : SensorSetup W φ m B K u), RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ (θ M : ℝ) (t v o : ℕ),
    ∀ᶠ A in atTop, ∀ {N C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) → ‖x.2.1‖ ≤ 1 →
      ∀ {j : ℕ} (_hj : j < Tangent.Radii.count N A θ) {y : ℝ} (e : s.Shot y),
      Tangent.Radii.radius N A θ j ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (j+1) →
      Real.exp y ≤ (⌊A⌋₊:ℝ)^t * Tangent.Radii.radius N A θ 0 →
      ∀ {X : Column} {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H) →
      0 ≤ d.mildFullMajor hσ X H j → H ≤ Real.exp A*d.mildFullMajor hσ X H j →
      Real.exp (-2*A) ≤ (A^v)⁻¹ →
      d.SlidingCurrentSuppressed hσ X H j e (1+1) v o := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [sliding_gate_small_ready W φ hβ hu 512,eventually_gt_atTop (0:ℝ)] with B hgate hb
  intro q m K u g hcov hsc family hh hδ hgauge
  have hguard := terminal_safe (restartPrice_nonneg m K) family hh hb hδ hu hT hcov.1 hcov.2
  have htend : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [g.opening_screens hsc hb family hT hh hδ hu hgauge,
    htend.eventually (hgate m family hh hδ),htend.eventually hguard] with R hs hgate hguard
  filter_upwards [hs,htend.eventually hgate,htend.eventually hguard] with J hs hgate hguard
  intro θ M t v o
  obtain ⟨b,hb₀⟩ := opening_supply W φ m hb family.profiles (t*2+4) θ
  obtain ⟨a⟩ := short_initial_lenses q hσ uσ
  let d₀ := openingPower (t*2+4) b+t
  filter_upwards [hs,hguard,hgate (low_order d₀ (v+o)),hb₀ M,
    Cloud.eventual_half (by norm_num : (0:ℝ)<1) (↑(d₀+(v+o)):ℝ),
    eventually_ge_atTop (2304:ℝ),eventually_ge_atTop (1+|a.C|+q.setup.potential),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)]
      with A hs hguard hgate hb₀ hcost hA ha hπ hB N C x s d hreg hx hrun hg j hj y e hl hu' hstart X H hX
        hcrude hQ hhQ hv
  obtain ⟨hs,hcal⟩ := hs d hx hrun
  obtain ⟨hy,hi,_⟩ := d.earlier_shot_horizon e hu hj hl hu'
  obtain ⟨hj₀,hS,ht⟩ := d.short_window hj hB hl hu' hstart
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hface := (s.grid.first_spec
    (((s.grid.logPoint_mono (Nat.zero_le _)).trans e.arc.1).trans hy) hf.le).2.2
  have hp := (d.earlier_board_strength hx).1
  rw [neg_one_mul,Real.rpow_neg s.pos.le,Real.rpow_natCast] at hcost
  refine d.sliding_opening_low e hσ uσ a (b:=b) hj hy hA ha hπ hl hu' hstart hS hX ?_
    hcrude (hguard d.room.self_of_nhds hx hrun _ (s.grid.first_le (hy.trans hface)))
    hQ hhQ hv (hgate d hx hrun) hcost
  intro k hk
  exact hb₀ d hp hj (d.shot_between hj hl hu').2.1 hj₀ ht hs
    (fun _ _ h => hcal h) hreg hg hk hX


end Board
end Gauge
end Critical.Shield.Method.Vary
end

