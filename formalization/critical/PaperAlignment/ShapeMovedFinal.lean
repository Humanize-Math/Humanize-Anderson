import PaperAlignment.ShapeMovedReports
import PaperAlignment.ShapeMovedMature
import PaperAlignment.ShapeDriftFinal
import PaperAlignment.ShapeDriftRemoteFinal
import PaperAlignment.ShapeJumpCrude
import PaperAlignment.ShapeJumpSafety
import Critical.AnnulusFreeRareLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedFinalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedFinalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedFinalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Critical.Shape.Sweep (Broad)
variable {K₀ : ℝ}

theorem moved_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hJ : 0 < J) (broad : Broad W φ ψ m B K₀) :
    ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M →
      Schedule W φ ψ m .moved B J R C K τ M 0 0 := by
  have hsafe₀ := shape_safe (restartPrice_nonneg m K₀) family hh hb hδ hu hT broad.guard broad.screens
  filter_upwards [care_schedule W φ ψ m hb family hT hh hδ hu hgauge hJ broad,
    remote_schedule W φ ψ m hb family hT hh hδ hu hgauge broad J,
    shape_calibrated_all W φ ψ m hb family broad.base broad.high hT hh hδ hu hgauge J,
    shape_paired_rows W φ ψ m hb family K₀ broad.width broad.localized broad.guard
      broad.screens broad.bump hT hh hδ hu,
    shape_mid_power W φ ψ m hb family K₀ broad.bump hT hh hδ hu broad.width broad.localized,
    shape_crude_limit W φ ψ m hb family hT hh hδ hu broad J,
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hsafe₀]
    with R hc hr hcal hp hs hcr hprob τ hτ ht
  have ht' : τ ≤ 1/100000000 := by linarith only [ht]
  have hu' : τ ≤ 1/5000 := by linarith only [ht]
  have hτ' : τ ≤ 1 := by linarith only [ht]
  filter_upwards [hc hτ ht,hr hτ hu',hp J hτ hu',reports W φ ψ m hb family hh K₀ hτ,
    hcr hτ ht',eventually_ge_atTop (1:ℝ)] with M hcare hremote hrows hrep hcr hM C K hjump
  obtain ⟨D,c,hwork⟩ := hcare C K hjump
  filter_upwards [hremote C K,hwork,hcal,hrows,hrep,hcr,hs (2*J) hτ ht',hprob (2*J),
    work_box W φ ψ m B J hu K, payment W φ ψ m B hh,
    full_moments W φ ψ m B hh, drift_reserve W φ ψ m B hh,
    shape_coord_small (W:=W) (B:=B) φ ψ m,eventually_ge_atTop (Shot.transportStart β),
    eventually_ge_atTop (Real.exp 100),fresh_rows W φ ψ m B M hτ hτ',
    sampling_budget β hτ (ht'.trans (by norm_num))
      (show 0 < 256*(1+|M|) by positivity), FreeSum.shortage M hτ,
    FreeSum.aperture_price hτ (show 0 < 256*(1+|M|) by positivity),
    (tendsto_rpow_atTop (show 0 < τ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice),
    eventually_ge_atTop (14688:ℝ),eventually_ge_atTop FreeSum.normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop View.bufferConstant,
    rare_volume, (Real.tendsto_exp_div_pow_atTop 260).eventually (eventually_ge_atTop (4:ℝ))]
    with A hremote hwork hcal hrows hrep hcr hmid hprob hbox hpay hfull hdrift hcoord hstart hexp
      hf hbudget hshort hpallet hnoise hA hσ hstop hread hbuffer hvol hlarge
      F rₛ x d g hg hq hsup hfree hx hw ht₀ hpu hgood
  let s := F.pinned rₛ
  have h₀ : 0 < A := s.pos
  have hg' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  have hs₀ : d.SafeCost := fun _ hi => d.free_safe hfree hi
  have hpat := (hrows d hg.le hg' hw ht₀).2
  have hc := hcal d hw ht₀ hq hs₀ hpu
  have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp; linarith only [s.pos]
  have hg₀ : d.room.self_of_nhds.data.g ≤ 1 :=
    (values d.room.self_of_nhds.pos x d.room.self_of_nhds.inside).2.1.trans_le hg'
  have hr₀ := hpay d ha' hg₀
  have hrow : d.RowBudget := hcoord (r:=rₛ) (s:=s) d.room.self_of_nhds ha' _
  have hw₀ : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hw.2.2
  have hslope := hmid rₛ.property d (neg_neg A) hw₀ ht₀
  have he := hprob rₛ.property d.room.self_of_nhds (neg_neg A) hw₀ ht₀
    (s.endShot d.fit d.small) (show -Critical.Budget.a*A ≤ -A/100 by
      unfold Critical.Budget.a; linarith only [h₀])
  have hrare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) := by
    rw [hgood]
    have hscale : 256*(historyExponent m+62) ≤ restartPrice m K₀+2 := by
      unfold restartPrice
      linarith only [frozenExponent_history m K₀,historyExponent_nonneg m]
    exact he.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hscale h₀.le]))
  have hrem := hremote d g hg hq hsup hfree hx hw ht₀ hpu hgood
  have hprior := hwork d g hg hq hsup hfree hx hw ht₀ hpu hgood
  have hcrude := hcr d g hg hq hw ht₀ hs₀ hc
  have hlarge' : 4*A^260 ≤ Real.exp A := (le_div_iff₀ (pow_pos h₀ 260)).mp hlarge
  have hlog := (Real.le_log_iff_exp_le h₀).mpr hexp
  have hsmall : cellPrice A M ≤ A := by
    refine le_trans (b:=FreeSum.allowance A τ)
      (by linarith only [hshort.cash,show 0 ≤ cellPrice A M by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hshort.large
      (by linarith only [ht] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  have hl : M*Real.log A ≤ A := by
    refine le_trans ?_ hsmall
    unfold cellPrice
    have hu := abs_nonneg (M*Real.log A)
    refine le_trans ?_ (le_self_pow₀ (by linarith only [hu]) (by decide : (4:ℕ) ≠ 0))
    linarith only [hu,le_abs_self (M*Real.log A)]
  have hd : ∀ {i}, ∀ hi : i < Tangent.Radii.count A A τ, x.2.1/4 ≤ |d.rowDen hi| := by
    intro i hi
    have hcal := hc i hi.le
    unfold rowDen
    rw [hcal.1]
    exact hcal.2.1.trans (neg_le_abs _)
  intro a b Y hcen hinn v X j hj H hvel hX t
  obtain ⟨h₁,h₂,h₃⟩ := hbox d hw hq hfree hpu hcen
  have hne : forward (Tangent.Radii.radius A A τ 0) x.2.1 X ≠ 0 := by
    have hσ := d.fit.pos (Nat.zero_le _)
    have hρ : ∀ X : Bloc, forward (Tangent.Radii.radius A A τ 0) x.2.1 X = 0 ↔ X = 0 := by
      rintro ⟨a,b,t,U⟩
      simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
    exact mt (hρ _).mp hX
  have hH := pos_of_mul_pos_right ((norm_pos_iff.mpr hne).trans_le hvel) (Real.exp_pos _).le
  have hD := d.shapeNearbyCharge g hg hq v X hj.le (k:=j) (r:=0) (by omega) le_rfl
  dsimp only at hD
  rw [pow_zero,one_mul] at hD
  have hcost := remote_request d g hg hq (a:=a) (b:=b) (Y:=Y)
    (shapeSensor d.room d.fit d.small (upperValue d)) v hj.le hX hvel
  change |normalization A (Tangent.Radii.radius A A τ 0) (-A,x,(0:State)).2.1.2.1 X| ≤ Real.exp (8*A)*H at hcost
  rw [d.shapeFactor_eq,abs_of_pos (Shot.factor_pos _ _ _ _)] at hcost
  obtain ⟨h128,h256⟩ := hfull d ha' hg₀ hvel
  have hact := hpu hj.le
  rw [show -(1/50:ℝ)*A = -A/50 by ring] at hact
  obtain ⟨hnear,htight,hoff⟩ := hrep d hw hj hs₀ hc g hg hq hg' hprior
    a b Y h₁ h₂ h₃ hcen hinn v h128 h256 hvel hX hH hslope hact
  obtain ⟨hfresh,hroot⟩ := hf d hw g (hdrift d ha' hg₀) hrow hr₀ hlog hsmall hl hrare
    hj h256 hvel hcost family.moving hlarge' hoff
  have hord : (Tangent.Radii.order A A τ j : ℝ) ≤ Real.exp (2*A) :=
    (d.fit.order_high hlog hj).trans (Real.exp_le_exp.mpr (by linarith only [hA]))
  let T := readingLimit A*‖forward (Tangent.Radii.radius A A τ 0) x.2.1 X‖
  have ht₀ : 0 ≤ T := mul_nonneg (readingLimit_pos A).le (norm_nonneg _)
  have ht₁ : T ≤ A*T := le_mul_of_one_le_left ht₀ (by linarith only [hA])
  have hV : ‖forward (Tangent.Radii.radius A A τ 0) x.2.1 X‖ ≤ Real.exp (13*A)*T :=
    (le_mul_of_one_le_left (norm_nonneg _) ((Real.one_le_exp h₀.le).trans (readingLimit_ge A))).trans
      (le_mul_of_one_le_left ht₀ (Real.one_le_exp (by positivity)))
  have hDT := hcrude j hj.le X hX
  have hga : 1 ≤ x.2.1*A := by rw [mul_comm];exact d.origin_lower hw
  exact mature_move d hlarge' ht₀ ht₁ ht₀ hDT hV (hfull d ha' hg₀ hV).2 hX hne le_rfl hvol hord
    (d.preserved_safe family.moving _ hgood) g family.moving hr₀ hs₀ (by linarith only [hA])
    hH.le hvel hshort hnoise hg hga hτ' hD ⟨hrow,hstart,hexp⟩ hread hlog hM hg' ht'
    hbudget hτ hpallet hd hσ hstop h256 hrare hj hnear htight hfresh hroot
    (hrem a b Y hcen hinn v j hj hvel hX) hA hbuffer (hpat j hj) (hc j hj.le) t

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end