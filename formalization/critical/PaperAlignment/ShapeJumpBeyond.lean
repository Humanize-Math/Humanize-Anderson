import PaperAlignment.ShapeJumpSettle
import PaperAlignment.ShapeJumpReceive
import PaperAlignment.ShapeJumpRotation
import PaperAlignment.ShapeJumpMeasured
import PaperAlignment.ShapeJumpPlate
import PaperAlignment.ShapeJumpTrial
import PaperAlignment.ShapeJumpOld
import PaperAlignment.ShapeJumpLate
import PaperAlignment.ShapeMovedPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpBeyondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpBeyondSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpBeyondBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve
open TwoLoop.Return.FinitePart (segment)

theorem shapeBeyond (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (broad : Broad W φ ψ m B K) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (f n b₀ r : ℕ),
      60 ≤ f → 2 ≤ θ*b₀ → slotOfferWidth θ n b₀ ≤ f+2+2*(4*n) →
      slotDepth θ n b₀ ≤ f+2+2*(4*n) → historyWidth (2*n*b₀) ≤ f+2+2*(4*n) →
      pdepth θ (f+2+2*(4*n)) ≤ r → restartPower θ n b₀ (f+2+2*(4*n)) + 1 ≤ r →
    ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned rₛ) (-A,x,0) A θ M) {C : ℝ},
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned rₛ).rolling A x) P (-A/100) (2*R) →
      d.SafeCost → d.Certified → d.Pulses → x.2.1 ≤ 1 →
      ∀ (g : Regime C A θ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64)
        {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A → ∀ v : TangentV,
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      let X := Tangent.Match.ShapeSolve.test p a b Y v
      X ≠ 0 → ∀ {j} (hj : j < Tangent.Radii.count A A θ),
        let H := d.shapeRequest p z.size v X j
        let L := frozenExponent q m.H K + 400
        ∀ {E : Set (ℕ → Ω)},
          d.FrozenSurvey (j+1) f n (256*(L+16)+1) χ (4*(frozenExponent q m.H K+64)) E →
          d.shapeEarlierGuards p z.size v X j (r+2*n*b₀+2) χ →
          ∀ l ∈ between (F.pinned rₛ) A θ j, d.shapePrice hj X l H (historyExponent m+52) := by
  let L := frozenExponent q m.H K+400
  let u := 256*(L+16)+1
  let c := historyExponent m+52
  have hex := historyExponent_nonneg m
  have hfe := frozenExponent_history m K
  have hL : historyExponent m+400 ≤ L := by unfold L; linarith only [hfe]
  have hη : 0 ≤ historyExponent m+112 := by linarith only [hex]
  obtain ⟨C₀,_,hwindow⟩ := (shapeWindow W φ ψ q.setup.pos B zero_lt_one K hη).choose_spec
    (q:=q) rfl broad.window broad.localized family
  have hsafe₀ := shape_safe (restartPrice_nonneg m K) family hh hb hδ hu hT broad.guard broad.screens
  filter_upwards [shape_paired_rows W φ ψ m hb family K broad.width broad.localized broad.guard
      broad.screens broad.bump hT hh hδ hu,
    shapeUniform W φ ψ m hb family K broad.width broad.localized broad.spatial hT hh hδ hu,
    shapePulsePlates W φ ψ m hb family K broad.bump hT hh hδ hu broad.width broad.localized,
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hsafe₀,
    drift_slot_ready W φ ψ m hb K family hT hh hδ hu broad.guard broad.screens]
    with R hp hgrad hplate hprob hslot θ hθ ht
  filter_upwards [hp J hθ (by linarith only [ht])] with M hrows χ hχ f n b₀ r hf hb' h₁ h₂ h₃ h₄ h₅
  let width := f+2+2*(4*n)
  let D := r+4+width+15
  have hD₁ : r+4 ≤ D := by unfold D;omega
  have hD₂ : width+3 ≤ D := by unfold D;omega
  have hD₃ : 12+3 ≤ D := by unfold D;omega
  have hf' : 5 ≤ f := by omega
  have ht' : θ ≤ 1 := by linarith only [ht]
  have hprice : c ≤ frozenExponent q m.H K+16 := by unfold c;linarith only [hfe]
  have hgain := div_pos (offset_pos hχ) (by norm_num : (0:ℝ) < 8)
  filter_upwards [hrows,hgrad J hχ,hplate (2*J) hgain,hprob (2*J),hslot J M θ hθ ht',
    shapeTrialRestarts W φ ψ m B M θ hh,shapePulseOld W φ ψ m B M θ K n b₀ hb' f,
    hwindow width n, count_length θ,eventually_ge_atTop (1:ℝ),eventually_ge_atTop |M|,
    shapeActiveRotated W φ ψ m B K hh (r+2*n*b₀+2) θ M c hprice hχ,
    shapeMeasuredStopped W φ ψ m hb family.profiles M c θ hχ hf' hb' h₄ h₃,
    shapeSettle W φ ψ m B K θ hh r D f n hf hD₂ h₄ hχ,
    shapeLate W φ ψ m B hχ (overhead θ D + (r+13)) n (show 1 ≤ f by omega),
    shapeFirstPrice W φ ψ m hb family.profiles K θ M width,Move.full_moments W φ ψ m B hh]
    with A hrows hgrad hplate hprob hslot hrest hold hwindow hlen hA hM hrotate hmeas hsettle
      hlate hearly hfull F rₛ x d C hw hy hs hc hpu hw' g hg hq a b Y ha hb₁ hY v z p X hX j hj H _ E hrep hguards
  let s := F.pinned rₛ
  have hvel : ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (13*A)*H := by
    have hu : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    exact shape_request d g hg hq (ha.trans hu) (hb₁.trans hu) (hY.trans hu)
      (shapeSensor d.room d.fit d.small (upperValue d)) v hj.le
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
  have hne : forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 := by
    have hσ := d.fit.pos (Nat.zero_le _)
    have hρ : ∀ X : TangentV, forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0 ↔ X = 0 := by
      rintro ⟨a,b,t,U⟩
      simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
    exact mt (hρ _).mp hX
  have hw₀ : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hw.2.2
  obtain ⟨hp,T,hT₁,hT₂,hT₃⟩ := hgrad d hw hy hj
  intro l hl
  rcases le_or_gt (F.grid.t (l+1)) (A^width*F.grid.t 0) with ht₀|ht₀
  · exact hearly d hw hs hc hpu hp g hg hq ha hb₁ hY v hj hH l hl ht₀
  have hslot' := hslot d hw hy hw' g X
  have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
    fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
  have hsig := d.sensor_signals
  obtain ⟨ε,D₂,κ,o,hε,hw₁⟩ := hwindow rₛ s
  have hlag : (j:ℝ) ≤ A := (Nat.cast_le.mpr hj.le).trans (hlen d.fit)
  obtain ⟨hrow,_⟩ := hrows d hg.le hw' hw hy
  have hs₀ : d.SourceRows j 3 := by
    intro k _ _ hk
    have hu : DecisionJets W (segment φ ψ rₛ.val rₛ.property) m B := sensor_jets W _ m B
    exact ⟨(hu d.room.self_of_nhds (s.scheduled d.fit d.small hk.le).bound).2.2 _,hrow k hk.le⟩
  have hj' := hprob rₛ.property d.room.self_of_nhds (neg_neg A) hw₀ hy
    (s.scheduled d.fit d.small hj) (d.radius_upper hj)
  obtain ⟨hrep₀,hbad⟩ := d.shapeStoppedError hj hA hj' hrep
  obtain ⟨hrep₁,hg₀⟩ := d.shapeUnion hrep₀ (by linarith only [hfe]) hT₁ hT₂ hT₃
  have hnear (i : ℕ) (hi : j-r ≤ i) (hi' : i ≤ j) :
      (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^r * H :=
    d.shapeNearbyCharge g hg hq v X hj.le (r:=r) hi hi'
  have hu' : L+15 ≤ u := by unfold u; linarith only [hex,hL]
  have hold₀ := hold d (a:=r) (u:=L+15) (c:=frozenExponent q m.H K+1) hj hsig hline g hslot' hH
    (fun _ hi hk => d.shapeNearbyCharge g hg hq v X hj.le (r:=slotLag θ n b₀+depth θ) hi hk)
    hl ht₀ h₁ h₂ h₅ (by linarith only [hL]) (by linarith only [hfe])
    (d.frozen_smaller hrep₀ hu') hε hw₁
  have hrestart := @hrest A C J F rₛ (-A,x,0) d j l 3 D r (L+15) X H hj hw hw' g hs hlag hH hvel hnear
    hne hs₀ hD₁ hD₃ (by linarith only [hL]) hold₀
  rw [add_sub_cancel_right] at hrestart
  have hdata : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]; exact hw'
  obtain ⟨hV,hV'⟩ := hfull d (by dsimp;linarith only [F.pos]) hdata hvel
  have hpl : d.PulsePrices (frozenExponent q m.H K) (offsetGain χ/8) := by
    intro l' h' t' ht' ht''
    exact hplate rₛ.property d (neg_neg A) hw₀ hy h' ht' ht''
  have hrot := hrotate d hsig hw hj hs hc hpl g hg hq hw' v X hV hV' hvel hne
    (n:=n) (E:=E) hf' l hl
  have hm := hmeas d hsig hw hs hc g hg hq hj hrep₀ ha hb₁ hY v hH hV hguards l hl hrot
  have hfr := hsettle d (L:=L) hj hw hw' hs hc hM g hl hH hvel hne hnear
    (by unfold L;linarith) hrep₀.measurable hrep₁.measurable subset_union_left hbad hp hg₀ hm hrestart
  have hu₁ : L+14 ≤ u := by linarith only [hu']
  exact hlate d hj hl hV ht₀.le hε zero_le_one (by linarith) hw₁ (d.frozen_smaller hrep₁ hu₁) hfr

end Board
end Gauge
end Critical.Shield.Method.Vary
end
