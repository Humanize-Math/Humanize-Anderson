import Critical.TransitPairBetween
import Critical.TransitPairRefine

/-! The two measurements need only be preserved up to small errors.
The same-operator case, interval bounds and exact correction are internal. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitPairLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {y : Record.Box} {a c R : ℝ} {D : Set ℝ} {F : ℝ → ℝ}

private theorem same_lift {w y : Record.Point (scale (j+1)) 2}
    (hi : w.i = y.i) (hG : w.G = y.G)
    (h : LiftPoint W φ m B R j w w.c) : LiftPoint W φ m B R j y w.c := by
  rcases w with ⟨i,c,G,_,_,_,_⟩
  rcases y with ⟨l,a,H,_,_,_,_⟩
  change i = l at hi
  change G = H at hG
  subst l H
  exact h

def NearlyMatched (J : ℝ) (j : ℕ) (w y : Record.Box) : Prop :=
  let v := p.installed f A z J
  let w' := v.point (j+1) w
  let y' := v.point (j+1) y
  let G := v.physicalMean φ W d B s m (v.radialChoice d B s) j
  let E := Real.exp (-(8*(2*z.σ))*scale j)
  ∃ a, LiftPoint W φ m B b.B j y' a ∧
    |v.alongMean φ W d B s m (j+1) y a - v.localMean φ W d B s m (j+1) w| ≤
      correctionSize d.s.β E/2 ∧
    |G w'.i w'.G w'.c - G y'.i y'.G a| ≤ E/4

def Lifts (J u : ℝ) : Prop :=
  let v := p.installed f A z J
  let R := (3/2)*b.B
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → v.Guard i x (l+1) → p.Present f A i x l →
      let w := v.record i (v.plan i).base (l+1)
      let y := v.record i x (l+1)
      v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m R (v.point (l+1) w) l →
      v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m R (v.point (l+1) y) l →
      ¬v.Same (l+1) w y → p.NearlyMatched f A z J l w y

variable {p f A z} [StandardBorelSpace Ω] [Nonempty Ω]

theorem adjustable (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b))
    (A : ℝ) (z : Transit)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hr : 80 ≤ b.B)
    (hw : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j) :
    let v := p.installed f A z J
    ∀ᶠ l in atTop, ∀ {w y : Record.Box},
      v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) w) l →
      v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) y) l →
      (¬v.Same (l+1) w y → p.NearlyMatched f A z J l w y) →
      v.PairAdjustment φ W d B s m J (4*(2*b.B)) l w y := by
  intro v
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun j => 1/Real.sqrt (scale (j+1))) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      hh.inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((p.pair_boxes f A z hs hj hJ data).and ((scale_tendsto.eventually hw).and
    ((hh.eventually (gate_links W φ m B data.close)).and
    ((scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))).and
    ((he.eventually (ge_mem_nhds (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity))).and
    (hseg.and (v.refinable φ W d B s m data le_rfl hj (by linarith only [hr]) hJ
      (by linarith only [hr]) hs)))))))
  filter_upwards [eventually_ge_atTop j₀] with l hl
  intro w y hc hs hc' hs' hm
  obtain ⟨hbox,hwin,hlink,hN,hn,hseg,hfix⟩ := h₀ _ hl
  let w' := v.point (l+1) w
  let y' := v.point (l+1) y
  have hy : LiftPoint W φ m B b.B l y' y'.c := ⟨y'.mass,hs'⟩
  have hint {a : ℝ} (ha : LiftPoint W φ m B b.B l y' a) :=
    p.pair_between f A z (y:=y) (hbox _ hc') hwin hlink hr hN hn hseg hc' ha hy
  by_cases hsame : v.Same (l+1) w y
  · have hw : LiftPoint W φ m B b.B l w' w'.c := ⟨w'.mass,hs⟩
    have hu := hint (same_lift hsame.1 hsame.2 hw)
    refine ⟨w'.c,w'.mass,fun _ => rfl,?_,hu _ (Nat.le_succ l),hu _ le_rfl,?_⟩
    · dsimp only
      rw [← hsame.1,← hsame.2]
      rfl
    dsimp only
    rw [← hsame.1,← hsame.2,sub_self,abs_zero]
    exact div_nonneg (Real.exp_pos _).le (by norm_num)
  obtain ⟨a,ha,hf,hg'⟩ := hm hsame
  exact hfix.adjust hseg hN z.pos hsame hc' ha.1 ha.2 (hint ha) hf hg'

theorem Lifts.adjustments (h : p.Lifts f A z J u)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hr : 80 ≤ b.B)
    (hw : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j) :
    p.Adjustments f A z J u := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (p.adjustable f A z hs hj hJ hr hw data hseg)
  filter_upwards [h,eventually_ge_atTop j₀] with j h₁ hj₀
  filter_upwards [h₁] with i h
  intro hready x l hl hl' hv hg hp w y hc hs hc' hs'
  exact h₀ l (hj₀.trans hl) hc hs hc' hs' (h hready x l hl hl' hv hg hp hc hs hc' hs')

end Batch
end Critical.Shield.Method.Vary
