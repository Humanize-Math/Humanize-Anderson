import PaperAlignment.EarlierFocusedCalibrated

/-! The short time norm and the rescaled parameters govern the actual near response. The unweighted input norm may lose exp(12 A). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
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
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

structure TrialBudget (s : Gauge W φ m B A) (w : Input) (r : ℝ) (X : TangentV) (H : ℝ) : Prop where
  full : ‖forward r w.2.1.2.1 X‖ ≤ Real.exp (12*A)*H
  scale : forward r w.2.1.2.1 X ≠ 0 → scaling w A r X ≤ H
  short : shortSize s (forward r w.2.1.2.1 X) ≤ 4*H
  drift : ‖kinetic (forward r w.2.1.2.1 X).2.1‖ ≤ H

theorem TrialBudget.nn {H : ℝ} (t : TrialBudget s w r X H) : 0 ≤ H :=
  (norm_nonneg _).trans t.drift

theorem TrialBudget.global {H : ℝ} (t : TrialBudget s w r X H) :
    ‖forward r w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
  t.full.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [s.pos])) t.nn)

theorem trial_jump_global_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Bound ν₀ 256 (d.rowEntry hk X e.bound e.arc u)
        (Real.exp ((historyExponent m+56)*A)*H) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M s w d ha hw X H hv k hk t e u
  have hp := s.pos
  have hf := hv.global
  have hh := h d ha hw X hf
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₀' : d.AllRadii X 256 (Real.exp ((historyExponent m+52+4)*A)*H) := d.all_radii hh (by decide) (hr.trans hu) (hl.trans hu)
  rw [show historyExponent m+52+4 = historyExponent m+56 by ring] at h₀'
  exact ((h₀' hk e.bound e.arc).2 u).bound (d.rowEntry_measured_global hk X e.bound e.arc u)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}
open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ
open Alarm.OffBall
variable {i l : ℕ}
variable {K₀ : ℝ}

theorem trial_earlier_motion_256 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Capped ν₀ 256 (d.annularEntry e i k X u)
        (2*(Real.exp ((historyExponent m+56)*A)*H)) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M s w d ha hw X H hv i k hi hk t e u
  have hp := s.pos
  have hf := hv.global
  have hh := h d ha hw X hf
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₀' : d.AllRadii X 256 (Real.exp ((historyExponent m+52+4)*A)*H) := d.all_radii hh (by decide) (hr.trans hu) (hl.trans hu)
  have he := d.annularEntry_eq e hi hk X u
  have hm := ((h₀' hk e.bound e.arc).2 u).sub
    ((h₀' (hi.trans hk) e.bound e.arc).2 u) (by decide)
  rw [←two_mul,show historyExponent m+52+4 = historyExponent m+56 by ring] at hm
  exact hm.major (he.mono fun _ h => (congrArg norm h).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k : ℕ}
local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)
local instance iEarlierTrialBudget2Measurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierTrialBudget2Borel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "Q₀" => allowance N θ
open Room Even

theorem trial_earlier_motion_paid (hj : j < endIndex)
    (hret : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hH : 0 ≤ H) (hv : TrialBudget s w (r₀) X H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ Q₀)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hcol : colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hg : 0 < w.2.1.2.1) (hd : w.2.1.2.1/4 ≤ |d.rowDen hj|) :
    d.MotionPaid hj X H := by
  letI := d.slice_pos hj
  let Z := Real.exp (-A)*H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hv' : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Z := by
    unfold Z
    rw [←mul_assoc,←Real.exp_add]
    exact hv.full.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hH)
  have hgen := d.genuine hret hs hj hn hZ hv' hq hw
  have hN := zero_lt_one.trans d.fit.positive
  have hR : 0 ≤ (load₀).D j X + reserve N Z/2 := by
    have := (d.reading_nonnegative X j hj.le).1
    unfold reserve
    positivity
  have h₁ := d.floor_le_paperMajor hj.le X hH hl
  have hP : (load₀).D j X + reserve N Z/2 ≤ 2*d.paperMajor X H j := by
    have hf : reserve N Z ≤ Z := by
      unfold reserve
      rw [←Real.rpow_add hN]
      linarith only [hZ,mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le
          (show (1/5000:ℝ)+(-1/8:ℝ) ≤ 0 by norm_num)) hZ]
    rw [d.reading_charge _ hj.le]
    change Z ≤ _ at h₁
    linarith only [hf,h₁,hZ,d.charge_le_paperMajor hj.le X hH]
  have hpos := d.fit.pos hj.le
  have hr : rad j ≤ (σ₁)/4 := by
    rw [←inv_order hj,←one_div,div_right_comm (c₁*Real.log N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hl,mul_nonneg (abs_nonneg M) (zero_le_one.trans hq.scale)]
  have hu : rad j ≤ 1 := hr.trans (by linarith only [hc.small])
  intro r h b i
  refine (d.earlier_motion_cell hj hgen hq.scale hc hcol hg hR hd hr hpos hu h b i).mono ?_
  unfold motionPayment
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hg.le)
    (by positivity)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
open Alarm.OffBall Alarm.Selection FlatBoard

theorem SensorSetup.trial_earlier_paid {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ (X : Column) {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  have hc' : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    spin_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hcal hs
  filter_upwards [hcal,ht.eventually hs] with J hcal hs
  intro θ hθ M
  let c := 256*(1+|M|)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hcal.and hs)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    retention W φ m B hh,FreeSum.shortage M hθ,FreeSum.aperture_price hθ hc,
    FreeSum.eventual_clearance hθ hc,annular_powers hθ zero_lt_one,
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice)] with N hT hN hr hshort hcol hc' har hw'
  constructor
  · have hg := har.2.2.2.1
    unfold Tangent.Radii.window at hg
    linarith only [hg,har.2.2.2.2.2]
  intro A x s d hw hg hq hrun X H hv j hj
  let h := d.room.self_of_nhds
  have hA := s.pos
  have hh₀ : A/2 ≤ -(-A,x,(0:State)).1 := by
    change A/2 ≤ - -A
    linarith only [hA]
  have hx : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hw.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hcal,hs⟩ := hT' A (hT.trans d.fit.low)
  specialize hs h hs' hrun
  have hu (j : ℕ) (h : j ≤ Tangent.Radii.count N A θ) :
      Real.log (Tangent.Radii.radius N A θ j) < -β*A := (d.radius_upper h).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hβ hA.le,hA])
  have hs₁ : d.SafeCost := by
    intro j h
    apply hs
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    have ht₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
    exact s.grid.first_le ((hu j h).le.trans (s.grid.first_spec ht₀ he.ge).2.2)
  intro r h₀ b i
  exact d.trial_earlier_motion_paid hj (hr d hh₀ hs₀) hs₁ hN har.1 hv.nn
    hv hshort hw' (hc' har.2.2.2.2.1 (d.slice_order hj)) hcol hg
    (hcal h d.room hw hq' hrun (s.scheduled d.fit d.small hj.le) (hu j hj.le)) h₀ b i

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

def TrialMotionBounds (E : Set (ℕ → Ω)) (κ γ K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
  ∀ j < endIndex, rad j ≤ obsR → ∀ u : PT,
    Capped ((ν₀).restrict E) 128 (d.motionReport e j X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR))*d.motionHeight X H j (obsR) κ 1) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      m₀/2*obsR + motionWindow M N θ * rad j ≤ R →
      Capped ((twins W (testing R u.1)).restrict (E ×ˢ E)) 128
        (fun z => d.motionReport e j X u z.1 - d.motionReport e j X u z.2)
        (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))

theorem trial_earlier_motion_bounds (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e E γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H) :
    d.TrialMotionBounds e E κ γ K₀ := by
  intro X H hX j hj hs u
  have hp : d.MotionPaid hj X H := fun {_} hr => hb X hX hj hr
  refine ⟨d.earlier_motion_off e hj hu hk hg hE ha hp u,?_⟩
  intro m₀ R hm hδ hr hn
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (obs) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((obsR)^2) = obsR := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := ((d.fit.site_le h (Nat.zero_le j) hj.le).trans hs).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  refine d.earlier_motion_close e hj hu hk hg hγ hγ' hN ha ha' hp u h ht hl hm hn ?_
    Measure.restrict_le_self (ae_restrict_mem (hE.prod hE))
  linarith only [h₁,hr,mul_le_mul_of_nonneg_right hδ (Real.exp_pos y).le]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}
private theorem earlier_interval_cap {α : Type} [MeasurableSpace α] {ρ : Measure α}
    (S : Finset ℕ) {V : ℕ → α → ℂ} {B : ℕ → ℝ}
    (h : ∀ j ∈ S, Capped ρ 128 (V j) (B j)) :
    Capped ρ 128 (fun z => ∑ j ∈ S, V j z) (∑ j ∈ S, B j) := by
  classical
  unfold Capped at h
  choose! f hf hmaj using h
  refine ⟨_,Bound.sum (C:=B) (T:=f) (by decide) S hf,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hmaj] with z hz
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hz)

theorem trial_earlier_interval (hk : k ≤ endIndex)
    (hK : 6*(K₀+2) ≤ historyExponent m) (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hc : d.TrialMotionBounds e ((h₀).safe (obs) ∩ Eᶜ) κ γ K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hs : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.annularEntry e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MotionInterval e i k X H κ γ K₀ := by
  let S := (h₀).safe (obs)
  intro u
  have hA : 1 ≤ A := by linarith only [s.large]
  have hH := hX.nn
  have hS : MeasurableSet S := (h₀).safe_meas e.bound
  have hh (j) (hj : j ∈ Finset.Ico i k) := hc X hX j
    ((Finset.mem_Ico.mp hj).2.trans_le hk) (hs j hj) u
  constructor
  · apply earlier_motion_discard hA hH hK hE hS hp (hZ u)
    rw [Finset.mul_sum]
    exact earlier_interval_cap (Finset.Ico i k) (V:=fun j => d.motionReport e j X u)
      (fun j hj => (hh j hj).1)
  intro m₀ R hm hφ hr hn
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  apply earlier_motion_discard_twin hA hH hK hE hS hp (hZ u)
    (Twin.first ν₀ hU) (Twin.second ν₀ hU)
  rw [Finset.mul_sum,Finset.mul_sum]
  have hz := earlier_interval_cap (Finset.Ico i k)
    (V:=fun j (z : (ℕ → Ω) × (ℕ → Ω)) => d.motionReport e j X u z.1 - d.motionReport e j X u z.2)
    (B:=fun j => 2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))
    (fun j hj => (hh j hj).2 m₀ R hm hφ hr (hn j hj))
  exact hz.major (.of_forall fun z => by rw [Finset.sum_sub_distrib]; exact le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialBudget6Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

theorem trial_earlier_motion_readings (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (ha : d.MotionGradient e ((h₀).safe (obs) ∩ Eᶜ) κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e ((h₀).safe (obs) ∩ Eᶜ) γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H)
    (hX : TrialBudget s w (r₀) X H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hs : (r₀) ≤ obsR) (hi : i ≤ k) (hk' : k ≤ endIndex)
    (hr : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.annularEntry e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MotionReadings e i k X H κ γ K₀ := by
  intro u
  have hS := (h₀).safe_meas e.bound
  have hz : AEStronglyMeasurable (d.annularEntry e i k X u) ((ν₀).restrict ((h₀).safe (obs))) :=
    ((d.rowEntry_measured hk' X e.bound e.arc u).sub
      (d.rowEntry_measured (hi.trans hk') X e.bound e.arc u)).congr
        (ae_restrict_of_ae (d.annularEntry_eq e hi hk' X u).symm)
  constructor
  · have hc := d.trial_earlier_motion_bounds e hu hk hg hγ hγ' hN hw he h ht hl
      (hS.inter hE.compl) ha ha' hb
    exact ((d.trial_earlier_interval e hk' hK hE hp hc hX hr hZ u).1).bound hz
  intro m₀ R hm hδ hr' hn
  refine earlier_near_recover (hm:=(OffBall.rawInfo W (testing R u.1)).le)
    (by linarith only [s.large] : 1 ≤ A) hX.nn hK hE hS hp (hZ u) hz ?_
  exact d.earlier_motion_sides_interval e hu hk hg hγ hγ' hN hw he h ht hl ha ha'
    (fun {_} hj {_} h => hb X hX hj h) hs hk' u hm hδ hr' hn

end Board
end Gauge
end Critical.Shield.Method.Vary
end