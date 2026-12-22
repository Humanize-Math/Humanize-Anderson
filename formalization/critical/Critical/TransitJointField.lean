import Critical.TransitJointMeasure
import Critical.TransitLevelSpeed
import Critical.TransitResetWalk
import Critical.TransitSeedCharge
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitJointFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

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
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}



open RealAxis (Controlled LawSteps)

def LevelField (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Seed.Plan β) (j : ℕ) (w y : Record.Box) (c : ℝ → ℝ) : Prop :=
  let n := j+1
  let N := scale n
  ∃ F : (Fourier → ℝ) → ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, ∃ d : RealAxis.Anchor φ (Seed.copy W 0),
      d.law = stateLaw W φ N (curve n w y (t,c t)) ∧ d.sized N (Seed.View.D q.half) (β/1000) ∧
        ∀ f, Controlled N f → d.average f = F f t) ∧
    ∀ f, Controlled N f → RealAxis.Along (F f) (Real.exp (-(β/200)*N))

private theorem fibre_record (z : Record.Box) (hL : (0:ℝ) ≤ 2)
    (t : ℝ) (ht : |t| ≤ 2*Real.exp (2*scale j)) :
    record (scale_pos j) (massFibre j z t) =
      ({z.point j 2 hL with c := t, mass := ht} : Record.Point (scale j) 2) := by
  obtain ⟨_,hi,hc,hG,_⟩ := massFibre_data z hL rfl t ht
  suffices hh : ∀ a b : Record.Point (scale j) 2, a.i = b.i → a.c = b.c → a.G = b.G → a = b from
    hh _ _ hi hc hG
  rintro ⟨i,x,G,_,_,_,_⟩ ⟨k,y,H,_,_,_,_⟩ hi hc hG
  change i = k at hi
  change x = y at hc
  change G = H at hG
  subst k y H
  rfl

theorem LevelField.resets {ρ : ℝ} (h : LevelField W φ q j w y f)
    (hN : 1 ≤ scale (j+1)) (hρ : ρ ≤ β/1000)
    (hL : (0:ℝ) ≤ 2) (e : Ends (β/2) D₀ (j+1) w y)
    (h₀ : f 0 = (w.point (j+1) 2 hL).c)
    (h₁ : |f 1| ≤ 2*Real.exp (2*scale (j+1))) :
    let V := Seed.copy W 0
    let a : Record.Point (scale (j+1)) 2 := {y.point (j+1) 2 hL with c := f 1, mass := h₁}
    RealAxis.Resets φ V ((w.point (j+1) 2 hL).law φ V) (a.law φ V)
      (scale (j+1)) (Seed.View.D q.half) ρ := by
  intro V a
  obtain ⟨F,hs,hh⟩ := h
  have hn := scale_pos (j+1)
  have hc := Seed.View.one q.half
  let μ := fun t => stateLaw W φ (scale (j+1)) (curve (j+1) w y (t,f t))
  have hr : LawSteps φ V (μ 0) (μ 1) (scale (j+1)) (Seed.View.D q.half) ρ 1 := by
    refine LawSteps.measured μ F hN (Real.exp_pos _).le ?_ hh ?_
    · intro t ht
      obtain ⟨d,hd,⟨hC,hv,hu⟩,ha⟩ := hs t ht
      exact ⟨d,hd,⟨hC,(mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ (by norm_num : (0:ℝ) ≤ 10)) hn.le).trans hv,hu⟩,ha⟩
    refine (Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hc)
    exact mul_le_mul_of_nonneg_right (by linarith only [hρ]) hn.le
  have hb : β/2 ≤ 1 := by linarith only [q.short]
  have hw : 0 < Record.Box.clock (j+1) w :=
    lt_of_lt_of_le (by positivity) (clock_range hb hn e.left).1
  have hy : 0 < Record.Box.clock (j+1) y :=
    lt_of_lt_of_le (by positivity) (clock_range hb hn e.right).1
  have hx : μ 0 = (w.point (j+1) 2 hL).law φ V := by
    dsimp only [μ]
    rw [h₀,curve_left hw,stateLaw,dif_pos hn]
    exact congrArg (fun p : Record.Point (scale (j+1)) 2 => p.law φ V)
      (fibre_record w hL _ (w.point (j+1) 2 hL).mass)
  have hz : μ 1 = a.law φ V := by
    dsimp only [μ]
    rw [curve_right hy,stateLaw,dif_pos hn]
    exact congrArg (fun p : Record.Point (scale (j+1)) 2 => p.law φ V) (fibre_record y hL _ h₁)
  rw [← hx,← hz]
  exact hr.close (by rw [Nat.cast_one];exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hN))

end Gauge
end Critical.Shield.Method.Vary
