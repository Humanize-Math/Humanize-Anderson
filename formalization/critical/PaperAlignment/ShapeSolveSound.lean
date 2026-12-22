import PaperAlignment.ShapeSolveInner
import PaperAlignment.ShapeSolveVanish
import PaperAlignment.ShapeSolveCalibrated
import Critical.TangentThermalPresound
import PaperAlignment.ShapeDriftCloud
import PaperAlignment.ShapeSolveDualPlate
import PaperAlignment.ShapeSolveMix
import PaperAlignment.ShapeSolveEarlyWindow
import PaperAlignment.ShapeMovedBudget
import Critical.MeterSensorRadius
import Critical.MeterSensorInner
import Critical.TangentDuoInner
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSoundOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveSoundSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveSoundBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move Alarm.OffBall

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem ready_clipping (hc : SegmentClipping W φ ψ (2*(crudePrice m+2)) B) :
    SegmentClipping W φ ψ (cloudRate m+10) B := by
  obtain ⟨T,ht⟩ := hc
  have he : cloudRate m+10 ≤ 2*(crudePrice m+2) := by
    unfold cloudRate
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  exact ⟨T,fun i hi hg _ hu => (ht i hi hg hu).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add he (le_refl 1))) i.length_pos.le))⟩

theorem ready_cloud (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : SegmentClipping W φ ψ (2*(crudePrice m+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (J : ℝ) :
    ∀ᶠ R in atTop, ∃ n : ℕ, 0 < n ∧ ∀ r : ℕ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State} {τ M : ℝ}
      (d : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) → d.Sound n r := by
  have he : 0 ≤ cloudRate m := by
    unfold cloudRate
    linarith only [historyExponent_nonneg m]
  filter_upwards [shape_cloud W φ ψ m hB family (ready_clipping hc) he hT hh hδ hu] with R hR
  obtain ⟨n,hn,h⟩ := hR J
  refine ⟨n,hn,fun r => ?_⟩
  filter_upwards [h (historyWidth (2*n*r))] with A ha F r₀ x τ M d hx hv
  exact ⟨d.room.self_of_nhds.measurable_scatter _ _ _,ha d hx hv (le_refl _)⟩

theorem slot_zero (hk : k ≤ endIndex) (hl : l ≤ F.grid.k) (ht : y ∈ F.grid.arc l) (p : Ends) :
    shapeSlot board hk 0 hl ht p =ᵐ[ν₀] 0 := by
  have he : arcDirectionAt (rad 0) w.2.1.2.1 0 = 0 := map_zero (directionAt (rad 0) w.2.1.2.1)
  filter_upwards [fedValue_idle board hk l] with z hz
  let a := (stageRoom).contact hl ht
  have hi : insertion a z 0 = 0 := by
    apply norm_le_zero_iff.mp
    have hh := Shot.insertion_norm a z 0
    simp only [show kinetic (0:State) = 0 from rfl,norm_zero,mul_zero,zero_mul] at hh
    exact hh
  simp only [shapeSlot,totalMotion,hz,Pi.zero_apply,inputJet_idle (stageRoom) _ hl,
    add_zero,he,Prod.snd_zero,Prod.fst_zero,Shot.markedLeg,zero_mul]
  change -⟪a.G z (markedSource a p.1),insertion a z 0 (markedSource a p.2)⟫_ℂ = 0
  rw [hi,ContinuousLinearMap.zero_apply,inner_zero_right,neg_zero]

theorem empty_slots (hj : j < endIndex) {c F' : ℝ} (hh : 0 ≤ H) :
    SlotProof board hj 0 w.2.1.2.1 H c F' := by
  have hn := zero_lt_one.trans board.fit.positive
  intro l _ t ht ht' hl p
  let X := shapeSlot board (lagged hj) 0 hl ht p
  let S := (stageRoom).safe l
  have hs : X =ᵐ[ν₀] 0 := slot_zero board (lagged hj) hl ht p
  have h₀ := Alarm.Mass.pos t
  refine ⟨?_,?_,?_⟩
  · rw [kept_eq]
    refine ⟨fun _ => 0,Bound.zero.mono (by unfold Cubic.Warm.reach;positivity),?_⟩
    filter_upwards [hs] with z hz
    change ‖S.indicator X z‖ ≤ (0:ℝ)
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h,hz,Pi.zero_apply,norm_zero]
    rw [Set.indicator_of_not_mem h,norm_zero]
  · intro R _ _
    refine ⟨fun _ => 0,Bound.zero.mono (by unfold Cubic.Warm.loss insertionRate;positivity),?_⟩
    filter_upwards [ae_restrict_of_ae hs] with z hz
    change ‖X z‖ ≤ (0:ℝ)
    rw [hz,Pi.zero_apply,norm_zero]
  · intro R _
    have hm := (OffBall.rawInfo W (Metric.closedBall p.1 R)).le
    have hu := (Twin.first ν₀ hm).quasiMeasurePreserving.ae hs
    have hv := (Twin.second ν₀ hm).quasiMeasurePreserving.ae hs
    refine ⟨fun _ => 0,Bound.zero.mono (by unfold Cubic.Warm.loss insertionRate;positivity),?_⟩
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_of_ae hv] with z hz hz'
    change ‖X z.1 - X z.2‖ ≤ (0:ℝ)
    rw [hz,hz',Pi.zero_apply,Pi.zero_apply,sub_zero,norm_zero]

theorem nonzero_forward (X : Bloc) (hg : 0 < g) (hs : 0 < σ)
    (hX : X ≠ 0) : forward σ g X ≠ 0 := by
  intro hv
  have he : -X.1 = 0 := congrArg Prod.fst hv
  have hm : X.2.1 / σ^2 = 0 := congrArg (fun t => t.2.1.1) hv
  have hg' : X.2.2.1 / (2*g) = 0 := congrArg (fun t => t.2.1.2.1) hv
  have hk : X.2.2.2 = 0 := congrArg (fun t => t.2.1.2.2) hv
  exact hX (Prod.ext (neg_eq_zero.mp he) (Prod.ext ((div_eq_zero_iff.mp hm).resolve_right (by positivity))
    (Prod.ext ((div_eq_zero_iff.mp hg').resolve_right (by positivity)) hk)))

end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveLensOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveLensSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveLensBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move

theorem quiet_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hh : 103 < m.H) (K : ℝ) (hu : β ≤ 1/100000000) (hτ : 0 < τ) (M : ℝ) :
    ∃ c F' : ℝ, 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {J C : ℝ} {w : Input}
    (board : Board (F.pinned r₀) w A τ M), w ∈ Plate β J A →
    board.SafeCost → board.Certified → board.Pulses →
    (∀ i : ℕ, board.PulseSlope i (frozenExponent q m.H K)) →
    ∀ (h : Regime C A τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * A ≤ 64)
      {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
      ∀ (x : Bloc) {j : ℕ} (hj : j < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p
          ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      ‖forward (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (X ≠ 0 → EighthTests board X hj H) → Target board .rows hj X w.2.1.2.1 H c F' := by
  obtain ⟨a⟩ := Room.lens_charges q
  obtain ⟨b⟩ := Room.initial_lenses q
  let γ := (Room.open_focused q).choose
  let L := focusRatio m
  have hx := (Room.open_focused q).choose_spec.2
  obtain ⟨hpos,hdep,hc'⟩ := focusRatio_ge m
  have he : 7 ≤ γ*L := by
    unfold γ L
    linarith only [hc',historyExponent_nonneg m]
  let D := 163850*L
  have hD : 0 < D := by unfold D L;linarith only [hpos]
  let c := min (min (a.κ/6000) (b.γ/4)) ((1/3200)/D)
  have hc : 0 < c := lt_min (lt_min (div_pos a.hκ (by norm_num)) (div_pos b.pos (by norm_num)))
    (div_pos (by norm_num) hD)
  have hcl : c*D ≤ 1/3200 := (le_div_iff₀ hD).mp (min_le_right _ _)
  let u := historyExponent m + 52
  let F' := max 1 (nearThreshold m (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) M)
  have hF : 1 ≤ F' := le_max_left _ _
  have hb' : u ≤ frozenExponent q m.H K + 16 := by
    unfold u
    linarith only [frozenExponent_history m K]
  refine ⟨c,F',hc,?_⟩
  filter_upwards [early_window W φ ψ m hB hp b hτ M D, mature_window W φ ψ m B a hτ u D,
    Move.relay_budget W φ ψ m B hh M u _ (frozenExponent_nonneg m K) hb' hτ a.hκ,
    shape_scalable W φ ψ m B,Move.full_moments W φ ψ m B hh,shape_switch_ready W φ ψ m B,
    hx,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),ring_threshold he,
    Room.awake_cost q.setup.loss.K (awakeDepth τ+1),awake_allowance,
    marked_rows W φ ψ m B,shape_travel_all W φ ψ m B,eventually_ge_atTop (Room.startFactor B),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (200*Real.pi),eventually_ge_atTop L]
    with A hearly hmature hrelay hsc hfull hready hfocus hz hring hevent hawake hrows htr hR hA hπ hL
  intro F r₀ J C w board hP hsafe hcert hpulse hprice h hg hq v v' Y ha hb hY x j hj z p X H hX h₈
  have hw : w.2.1.2.1 ≤ 1 :=
    (h.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num))
  have hl : A/2 ≤ -w.1 := by linarith only [hP.1,(F.pinned r₀).pos]
  have hw' : board.room.self_of_nhds.data.g ≤ 1 :=
    (values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le hw
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  refine hrows board hl hsafe hpulse hP h hw hj hX ?_
  by_cases hn : X = 0
  · rw [hn]
    exact empty_slots board hj hH
  have hH' : 0 < H := pos_of_mul_pos_right
    ((norm_pos_iff.mpr (nonzero_forward X hg (board.fit.pos (Nat.zero_le _)) hn)).trans_le hX)
      (Real.exp_pos _).le
  have he₈ := h₈ hn
  have hs := hsc board hl hw' hX
  obtain ⟨hf,hf'⟩ := hfull board hl hw' hX
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm];exact board.origin_lower hP
  have hF' : nearThreshold m (segment φ ψ r₀.val r₀.property) M ≤ F' := le_max_right _ _
  have hquiet : SilentTests board X hj w.2.1.2.1 H c F' D := by
    rcases le_or_gt j (pdepth τ 32) with h₁|h₁
    · exact hearly board hP hga hF hF' ((min_le_left _ _).trans (min_le_right _ _))
        hj h₁ hsafe (fun i _ hi => hcert i hi) h hg hq ha hb hY x hH'
    refine hmature board h hP hga hH' hF hF' ((min_le_left _ _).trans (min_le_left _ _))
      hj h₁ hf ?_
    have hjets : DecisionJets W (segment φ ψ r₀.val r₀.property) m B :=
      sensor_jets W (segment φ ψ r₀.val r₀.property) m B
    have hlong := hrelay board hjets board.sensor_signals hP hj hsafe hcert h hg hq hw x X
      hf hf' hX hn (fun i _ _ => hprice i) (k:=j-1) (by omega) (Nat.sub_le _ _)
    exact hlong (j-(pdepth τ 32+1)) le_rfl (by omega)
  obtain ⟨h₂,h₆⟩ := hawake
  have hi := hquiet.inner h hpulse (fun {_} h₁ {_} h₂ =>
    htr (r₀:=r₀) (s:=F.pinned r₀) board.room.self_of_nhds hl
      (shapeMotion board (lagged hj) X) h₁ h₂) hP hu hR hA hc hcl
        (zero_le_one.trans hF) hH hevent h₂ h₆ he₈
  have hfee : 54000+2*(historyExponent m+52) ≤ γ*L := by
    unfold γ L
    linarith only [hc',historyExponent_nonneg m]
  refine hi.paired hdep h hτ hF' hu hP hs hfee ?_ hH he₈
  obtain ⟨_,hring',hshort,hleak⟩ := hring
  intro l hl' t ht ht'
  refine Room.Focused.ringScale (h:=board.room.self_of_nhds)
    (hfocus board.room.self_of_nhds hl'.le ht (hready F r₀) ?_ hpos)
    hpos hL hl' ht' (hready F r₀) hz hshort hleak hring'
  refine ⟨Real.exp_le_one_iff.mpr (by linarith only [F.pos,ht']),?_⟩
  rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
  linarith only [Real.add_one_le_exp (-t),ht',hπ]

end ShapeGauges
end Critical.Shield.Method.Vary
end
