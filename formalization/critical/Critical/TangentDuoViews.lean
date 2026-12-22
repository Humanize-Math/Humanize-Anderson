import Critical.TangentDuoCalibrated
import Critical.TangentDuoOld
import Critical.TangentDuoPrior
import Critical.TangentDuoAdaptive
import Critical.TangentDuoRotated
import Critical.TangentDuoMeasures
import Critical.TangentDuoStopped
import Critical.TangentSlotStopped
import Critical.TangentSlotPulsePlate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoViewsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even


/-- The compensating velocity need not decay from one heat radius to another.
Use the same upper bound for every earlier response throughout the induction. -/
theorem SensorSetup.flat_views {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ →
    ∃ (χ : ℝ) (r D f n : ℕ), 0 < χ ∧ 1 ≤ f ∧
      f+2+2*(4*n)+3 ≤ D ∧ pdepth θ (f+2+2*(4*n)) ≤ r ∧
    ∀ᶠ N in atTop, ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → d.SafeCost → d.Certified → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → ‖w.2.1.2.1‖ ≤ 1 →
      Regime C N θ → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      ∀ j, ∀ hj : j < Tangent.Radii.count N A θ, ∃ E : Set (ℕ → Ω),
        d.FrozenSurvey (j+1) f n u χ (frozenExponent q m.H K+1) E ∧
        d.Relaxed hj X r D f n u H χ E := by
  let c₀ := 2*historyExponent m+60
  have hu : 25 ≤ u := by linarith only [h.large,historyExponent_nonneg m]
  have hid : SensorIdentity W φ m B := by
    intro A s w h j hj
    obtain ⟨h₁,h₂,h₃⟩ := hd h hj
    exact ⟨h₁,h₂,h₃ _⟩
  have hheat : HeatedPlates W φ m B (plateDepth (frozenExponent q m.H K)) :=
    Room.heat_on_plate W φ m hB family (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial
      hT hh hδ hβ hg
  have hs := stopped_survey W φ m hB family (by linarith only [hu] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  have hv := flat_adaptive W φ m hB zero_lt_one K ((le_max_right _ _).trans h.width)
    h.localized family h.spatial hT hh hδ hβ hg hid hheat hcover
  have hprev := flat_previous W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.spatial hT hh hδ hβ hg
  have hpulse := pulse_plates W φ m hB family K h.spatial hT hh hδ hβ hg hd
    ((le_max_right _ _).trans h.width) h.localized
  let η := max 0 (frozenExponent q m.H K) + 26
  have hη₀ : 0 ≤ η := add_nonneg (le_max_left _ _) (by norm_num)
  have he₀ : historyExponent m+87 ≤ η := by
    unfold η
    linarith only [frozenExponent_history m K,le_max_right 0 (frozenExponent q m.H K)]
  obtain ⟨C₀,_,hwindow₀⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K hη₀).choose_spec
    (q:=q) rfl (m:=m) ((le_max_left _ _).trans h.width) h.localized family
  have hwin := flat_old_windows W φ m hB K h.localized family hT hh hδ hβ hg hd
    hcover he₀ ⟨C₀,hwindow₀⟩
  filter_upwards [hs,hv,hprev,hpulse,hwin] with R h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with J h₁ h₂ h₃ h₄ h₅
  obtain ⟨n,_,χ,hχ,hv⟩ := h₁
  intro θ M hθ
  let b := ⌈2/θ⌉₊
  let f := 60 + historyWidth (2*n*b) + slotOfferWidth θ n b + slotDepth θ n b
  let width := f+2+2*(4*n)
  let r := pdepth θ width + restartPower θ n b width + 1
  let D := width + r + 4
  let o := r+2*n*b+2
  have hf : 60 ≤ f := by unfold f; omega
  have ht : 2 ≤ θ*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hD : f+2+2*(4*n)+3 ≤ D := by unfold D width; omega
  have hr : pdepth θ (f+2+2*(4*n)) ≤ r := by change pdepth θ width ≤ r; unfold r; omega
  have hW : historyWidth (2*n*b) ≤ f+2+2*(4*n) := by unfold f; omega
  refine ⟨χ,r,D,f,n,hχ,by omega,hD,hr,?_⟩
  have hη : 0 < offsetGain χ/8 := div_pos (offset_pos hχ) (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hv f)
  obtain ⟨L',hL'⟩ := eventually_atTop.1 (h₄ hη)
  filter_upwards [h₂ hχ r D (by unfold D; omega) θ M, h₃ hχ r D f n o (by omega) θ M hη hD hr,
    h₅ M θ n b ht f, eventually_ge_atTop L,eventually_ge_atTop L',
    flat_128 W φ m B hnorm (by linarith only [hh]),
    stopped_prior W φ m B h.localized hd θ,
    flat_stopped W φ m B c₀ θ hd hχ ht hr hW,
    flat_prior (B:=B) W φ m hh M θ,
    flat_rotated W φ m B K h.localized hh r n b θ M c₀ hχ,
    flat_measures W φ m hB family.profiles r n b θ M c₀ hχ]
    with N hslices hnext hwindow hl hl' hscale hstop hmeasured hprior hactive hrotate
  intro A C w s d hsig hline hsc hcert hw hy hw₁ g X H hf₀
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hprice : d.PulsePrices (frozenExponent q m.H K) (offsetGain χ /8) := hL' A (hl'.trans d.fit.low) d hw hy
  have hsc' := hscale d hsc hw₀ hw₁ hf₀
  let E (i : ℕ) := d.room.self_of_nhds.frozenCloud (level s N θ (i+1)) n (f+2+2*(4*n))
  let T (i : ℕ) := ∀ hi : i < Tangent.Radii.count N A θ,
    d.Relaxed hi X r D f n u H χ (E i)
  have h₇ : ∀ i, i < Tangent.Radii.count N A θ → T i := by
    refine d.flat_induction (X:=X) (H:=H) (r:=o) (χ:=χ) T ?_
    intro i hi hguards
    obtain ⟨hs₀,hsp⟩ := hL A (hl.trans d.fit.low) d hsig hw hy (k:=i+1) hi
    have har : d.RotatedSlices hi X r f n b u H χ (E i) := by
      refine hactive d hsig hw hi hsc hcert hprice g hw₁ hf₀ hsc' (by omega : 5 ≤ f) ?_
      intro _ l hℓ hgap
      exact hwindow d hsig hline hw hy g hw₁ hf₀ hi hℓ hgap (by unfold f; omega)
        (by unfold f; omega) (by change restartPower θ n b width+1 ≤ r; unfold r; omega)
        (by linarith only [h.large]) (by linarith only [frozenExponent_history m K]) hs₀
    have hme := hrotate d hsig hw hi hsc (fun k _ hk => hcert k hk) g hw₁
      hf₀ hsc' hguards (by omega : 5 ≤ f) har
    have hstopped := hmeasured d hsig g hi hs₀ hf₀ hsc' hme
    have hpassed := hstop d hsig hw hw₁ (D:=D) hi hf h.large' hχ hs₀.measurable hsp hstopped
    have had := hprior d hsc hw₀ hw₁ hf₀ hi
      (by linarith only [h.large] : historyExponent m+61 ≤ u) hpassed
    have hrel := hslices d hsc hcert hw hy hw₁ g hf₀ hi hu had
    refine ⟨fun _ => hrel,hnext d hw hy hsc hcert hw₁ g hf₀ hi
      (by linarith only [hu] : 24 ≤ u) hs₀ ?_ hrel⟩
    exact fun h => (hd h (s.scheduled d.fit d.small hi).bound).1
  intro j hj
  exact ⟨E j,(hL A (hl.trans d.fit.low) d hsig hw hy (k:=j+1) hj).1,h₇ j hj hj⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
