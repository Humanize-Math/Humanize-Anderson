import PaperAlignment.TargetJump
import PaperAlignment.SecantRawBalance

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetBalanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

theorem target_face {ρ₀ : ℝ} (hi : MeanPath.Interior (v.sample x) P R ρ₀)
    (hx : Trajectory.Body.Safe β J L x) (hf : v.FreeLevel x)
    (hstart : FirstStationary W φ m B (J/2) L K hb)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*L/20)
    (d : Board v (-L,x,0) L θ M) (hg : 0 < x.2.1)
    (hgain : |2*e.2.1| + ‖e.2.2‖ ≤ U) :
    let X := fixedColumn (Tangent.Radii.radius L L θ 0) x.2.1 e
    |X.2.1| ≤ (U+|X.2.1|)/20 + |d.physicalReadings.m 0 X| := by
  intro X
  have hs := hstart.on_level hi hx hf htime d.fit
    (d.price d.cumulant d.fourth)
  have hline : |d.physicalReadings.m 0 X + X.2.1| ≤
      Tangent.expense X.2.1 (X.2.2.1/x.2.1) ‖X.2.2.2‖/20 :=
    (hs X rfl).2.1
  have h₀ : X.2.2.1/x.2.1 = -(2*e.2.1) := by
    change -e.2.1*(2*x.2.1)/x.2.1 = _
    rw [div_eq_iff hg.ne']
    ring
  have h₁ : ‖X.2.2.2‖ = ‖e.2.2‖ := norm_neg _
  rw [Tangent.expense,h₀,abs_neg,h₁,abs_norm] at hline
  have hz := abs_sub (d.physicalReadings.m 0 X + X.2.1) (d.physicalReadings.m 0 X)
  rw [add_sub_cancel_left] at hz
  linarith only [hgain,hline,hz]

namespace FlatBoard

variable {ρ₀ : ℝ}

theorem target_balance (hz : v.TargetTrack J R T ρ₀ p z c)
    (hρ : |ρ₀| < R) (hR : 4800*R ≤ Real.sqrt N)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r)) (win : v.WalkWindow J K C hb)
    (d₀ : Board v (secantInput L (secantPath p z c k i) r) L θ M)
    (p₀ : FlatBoard d₀.room.self_of_nhds θ S)
    (hd : d₀.good = d₀.room.self_of_nhds.safe (Board.level v L θ (Tangent.Radii.count L L θ)))
    (hp : p₀.good = d₀.room.self_of_nhds.safe (v.grid.firstFace (-β*L)))
    (hfil : d₀.FilteredAtEnd) (hend : p₀.MeasuredEnd)
    (hJ : 1024 < J) (hQ : 1 ≤ Q) (hc : 768*(48*(1024/β^2)) ≤ 1601*Q)
    (hn : 0 < N) (hu : L ≤ 2*N) (ht : 0 < t)
    (hk : ‖e.2.2‖ ≤ t) (hl : |t⁻¹*e.2.1| ≤ 800/Real.sqrt N)
    (hgain : |2*e.2.1|+‖e.2.2‖ ≤ 1601*t)
    (he : 12*L ≤ Real.exp (5*L)) (hsmall : L^(1/50:ℝ) ≤ L/4)
    (hlog : 100 ≤ Real.log L) (hj : RawJumpAt W φ m B J R θ S L)
    (hw : Board.SafeRawTrialAt W φ m B J R θ M S L) :
    let a := Tangent.Radii.radius L L θ 0
    let Y := fixedColumn a ((line₀) r).2.1 e
    let U := 1601*(Q*t)
    v.TerminalControl ((line₀) r) e U ∧ |Y.2.1| ≤ U ∧
      (∀ j ≤ p₀.grid.part.count, p₀.terminalRows.D j Y ≤ L^(1/50:ℝ)*U) := by
  intro a Y U
  have ha : 256 ≤ L := by linarith only [win.length]
  have ha' := v.pos
  have hQ' := zero_lt_one.trans_le hQ
  have hU : 0 ≤ U := by unfold U; positivity
  let V := |Y.2.1|
  let D := (p₀.terminalRows.series Y).largest p₀.grid.part.count
  let H := U+V+D
  let σ := rawScale U V D L
  have hv : 0 ≤ V := abs_nonneg _
  have hD (j) (hj : j ≤ p₀.grid.part.count) : p₀.terminalRows.D j Y ≤ D :=
    (p₀.terminalRows.series Y).le_largest hj
  have hd₀ : 0 ≤ D := ENNReal.toReal_nonneg.trans (hD 0 (Nat.zero_le _))
  have hU₀ : 256*t ≤ U := by
    unfold U
    linarith only [le_mul_of_one_le_left ht.le hQ,ht]
  have hU₁ : 768*(48*(1024/β^2))*t ≤ U := by
    unfold U
    rw [← mul_assoc (1601:ℝ)]
    exact mul_le_mul_of_nonneg_right hc ht.le
  obtain ⟨hσ,_,hσp,hH,hJσ,_⟩ := rawScale_bounds ha hJ hU hv hd₀ hU₀ hU₁
  have hσc : 2*t ≤ σ := by
    have hh : (U+V)/256 ≤ σ := le_add_of_nonneg_right (by positivity)
    unfold U at hh
    linarith only [hh,hv,ht,le_mul_of_one_le_left ht.le hQ]
  have hlow : Real.exp (-2*L) ≤ a := by
    rw [← Real.le_log_iff_exp_le (p₀.grid.fit.pos (Nat.zero_le _))]
    exact le_trans (by linarith only [ha']) (Room.duo_start p₀.grid.fit hlog)
  have hnorm : ‖((0,e,0):Input)‖ ≤ Real.exp (4*L)*H :=
    stationary_norm ha'.le hlow hQ ht.le hgain (le_add_of_nonneg_right hd₀)
  have hread (j) (h : j ≤ p₀.grid.part.count) : p₀.terminalRows.D j Y ≤ H :=
    (hD j h).trans (le_add_of_nonneg_left (add_nonneg hU hv))
  have hcost : 48*(1024/β^2)*‖e.2.2‖ ≤ σ :=
    (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 48*(1024/β^2))).trans
      (by linarith only [hσp,hσ])
  have hterm := hz.raw_jump_control hi hr hf fr win.large (by linarith only [hb]) win.tiny
    hσ hcost hnorm hH he (by linarith only [ha]) ht hρ hR hσc hl hn hj p₀ hp hend hread
  have hfir : 0 < σ → V ≤ (U+V)/20 + 8*σ ∧ D ≤ L^(1/50:ℝ)*σ := by
    intro hpos
    have hx : Trajectory.Body.Safe β J L ((line₀) r) :=
      (hz.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.1
    have hin : MeanPath.Interior (v.sample ((line₀) r)) P R ρ₀ :=
      (hz.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.2
    have hg : 0 < ((line₀) r).2.1 := (Plate.coupling (plate_at_base hx) v.pos le_rfl).1
    have hmass : |e.1| * a^2 ≤ U+V := by
      change _ ≤ U+|-e.1*a^2|
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a)]
      exact le_add_of_nonneg_left hU
    have harc := raw_speed_arc (x:=(line₀) r) p₀.grid.fit hn hu ht hpos hσc hk hl hmass (hJσ hpos)
    have htrial := hw.apply hin hx fr hpos hterm harc d₀ p₀ hd hp hfil hend
    have hy : Y = readingVelocity a ((line₀) r).2.1 (-e) := fixed_reading _ _ _
    have hk₀ := target_face hin hx fr win.start win.time d₀ hg
      (hgain.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht.le hQ) (by norm_num)))
    refine ⟨hk₀.trans (add_le_add le_rfl ?_), (p₀.terminalRows.series Y).largest_le ?_⟩
    · change |d₀.physicalReadings.m 0 Y| ≤ _
      rw [hy]
      exact htrial.2
    · intro j hj
      change p₀.terminalRows.D j Y ≤ _
      rw [hy]
      exact htrial.1 j hj
  obtain ⟨hV,hσU,_⟩ := rawScale_absorb ha hsmall hU hv hd₀ hfir
  have hσ₀ : 0 < σ := by linarith only [hσc,ht]
  have hdu := (hfir hσ₀).2.trans (mul_le_mul_of_nonneg_left hσU (by positivity))
  refine ⟨?_,hV,fun j hj => (hD j hj).trans hdu⟩
  have hneg := hterm.rescale (-1)
  simp only [neg_one_smul,neg_neg,abs_neg,abs_one,one_mul] at hneg
  exact hneg.mono hσU

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
