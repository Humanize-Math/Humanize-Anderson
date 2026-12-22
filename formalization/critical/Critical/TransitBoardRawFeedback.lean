import Critical.TransitBoardRawJump

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawFeedbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


namespace FlatBoard

theorem raw_feedback {θ S : ℝ} {hb : β/2 ≤ 1/100000000}
    (d₀ : Board g (w₀) (A₀) θ M)
    (p : FlatBoard d₀.room.self_of_nhds θ S)
    (hd : d₀.good = d₀.room.self_of_nhds.safe (Board.level g (A₀) θ (Tangent.Radii.count (A₀) (A₀) θ)))
    (hp : p.good = d₀.room.self_of_nhds.safe (g.grid.firstFace (t₀)))
    (hfil : d₀.FilteredAtEnd) (hend : p.MeasuredEnd)
    (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (b : g.Large X (A₀)) (hs : radiusTime (t₀) ≤ β/2)
    (pt : g.LevelPoint w y f t) (hf : g.FreeLevel (levelState j w y f t))
    (hR : 0 ≤ R) (hJ : 1024 < J) (hL : 1 ≤ L) (hc : 768*rawCost (β/2) R ≤ 1601*L)
    (ha : 256 ≤ (A₀)) (he : 12*(A₀) ≤ Real.exp (5*(A₀)))
    (hsmall : (A₀)^(1/50:ℝ) ≤ (A₀)/4)
    (hlog : 100 ≤ Real.log (A₀)) (hk : D₀ ≤ Tangent.Origin.root (A₀))
    (hstart : FirstStationary W φ m.half B (J/2) (A₀) K hb)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*(A₀)/20)
    (hj : RawJumpAt W φ m.half B J (2*R) θ S (A₀))
    (hr : Board.RawTrialAt W φ m.half B J (2*R) θ M S (A₀)) :
    let r := Tangent.Radii.radius (A₀) (A₀) θ 0
    let Y := fixedColumn r (w₀).2.1.2.1 (v₀)
    let U := 1601*(L*(cost₀))
    g.TerminalControl (levelState j w y f t) (v₀) U ∧ |Y.2.1| ≤ U ∧
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ (A₀)*U) := by
  intro r Y U
  have ha' := scale_pos (j+1)
  have he₀ := (naturalSize_bound (w:=w) (y:=y) (show 1 ≤ (A₀) by linarith only [ha])).1
  have hL' := zero_lt_one.trans_le hL
  have hu : 0 ≤ U := by unfold U; positivity
  let V := |Y.2.1|
  let D := (p.terminalRows.series Y).largest p.grid.part.count
  let H := U+V+D
  let σ := rawScale U V D (A₀)
  have hv : 0 ≤ V := abs_nonneg _
  have hD (i) (hi : i ≤ p.grid.part.count) : p.terminalRows.D i Y ≤ D :=
    (p.terminalRows.series Y).le_largest hi
  have hd₀ : 0 ≤ D := ENNReal.toReal_nonneg.trans (hD 0 (Nat.zero_le _))
  have hU₀ : 256*(cost₀) ≤ U := by
    unfold U
    linarith only [le_mul_of_one_le_left he₀ hL,he₀]
  have hU₁ : 768*rawCost (β/2) R*(cost₀) ≤ U := by
    unfold U
    rw [← mul_assoc (1601:ℝ)]
    exact mul_le_mul_of_nonneg_right hc he₀
  obtain ⟨hσ,hσc,hσp,hH,hJσ,_⟩ := rawScale_bounds ha hJ hu hv hd₀ hU₀ hU₁
  have hgain := stationary_gain e d (by linarith only [hb]) hm ht f
  have hlow : Real.exp (-2*(A₀)) ≤ r := by
    rw [← Real.le_log_iff_exp_le (p.grid.fit.pos (Nat.zero_le _))]
    exact le_trans (by linarith only [ha']) (Room.duo_start p.grid.fit hlog)
  have hnorm : ‖((0,(v₀),0):Input)‖ ≤ Real.exp (4*(A₀))*H :=
    stationary_norm ha'.le hlow hL he₀ hgain (le_add_of_nonneg_right hd₀)
  have hread (i) (hi : i ≤ p.grid.part.count) : p.terminalRows.D i Y ≤ H :=
    (hD i hi).trans (le_add_of_nonneg_left (add_nonneg hu hv))
  have hterm := raw_terminal p hp hend path ht e d hm b (by linarith only [hb]) hs pt hf
    hR hσ hσp hnorm hH he (by linarith only [ha]) hj hread
  have hfir : 0 < σ → V ≤ (U+V)/20 + 8*σ ∧ D ≤ (A₀)^(1/50:ℝ)*σ := by
    intro hpos
    have ht' := Ioo_subset_Icc_self ht
    have hx := path.safe t ht'
    have h₁ : 1 ≤ (w₀).2.1.2.1 * Real.sqrt (A₀) :=
      one_le_two.trans (Real.two_le_pi.trans hx.strength.1)
    have hg := pos_of_mul_pos_left (zero_lt_one.trans_le h₁) (Real.sqrt_nonneg _)
    have hmass : |(v₀).1| * r^2 ≤ U+V := by
      change _ ≤ U+|-(v₀).1*r^2|
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r)]
      exact le_add_of_nonneg_left hu
    have harc := raw_arc (q:=q) p.grid.fit e d hm ht hpos hσc h₁ hmass (hJσ hpos)
    have hkin : ‖kinetic (levelState j w y f t)‖ ≤ Tangent.Origin.root (A₀)/(A₀) :=
      (e.matrix_close ht').trans (div_le_div_of_nonneg_right hk ha'.le)
    have hz := hr.apply (path.level t ht') hx hf hpos hkin hterm harc d₀ p hd hp hfil hend
    have hy : Y = readingVelocity r (w₀).2.1.2.1 (-(v₀)) := fixed_reading _ _ _
    have hk₀ := raw_start path ht hf hstart htime d₀ hg
      (hgain.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he₀ hL) (by norm_num)))
    refine ⟨hk₀.trans (add_le_add le_rfl ?_), (p.terminalRows.series Y).largest_le ?_⟩
    · change |d₀.physicalReadings.m 0 Y| ≤ _
      rw [hy]
      exact hz.2
    · intro i hi
      change p.terminalRows.D i Y ≤ _
      rw [hy]
      exact hz.1 i hi
  obtain ⟨hV,hσU,hHU⟩ := rawScale_absorb ha hsmall hu hv hd₀ hfir
  refine ⟨?_,hV,fun i hi => (hread i hi).trans hHU⟩
  have hz := hterm.rescale (-1)
  simp only [neg_one_smul,neg_neg,abs_neg,abs_one,one_mul] at hz
  exact hz.mono hσU

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
