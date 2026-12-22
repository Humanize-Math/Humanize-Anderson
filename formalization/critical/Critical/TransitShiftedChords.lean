import Critical.TransitShiftedMass
import Critical.TransitGateSuffix
import Critical.TransitResetTests

/-! All comparisons involving the displaced physical point, including
the partial first interval, now follow from its scan and its history. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitShiftedChordsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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



def ShiftedChords (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let T := 4*(2*b.B)
  8*(2*z.σ) < min (r.c/2) (d.s.β/120) ∧
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      (p.registered f A z J).valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      p.Present f A i x l →
          v.ShortClock (v.point (l+1) (v.record i x (l+1))) →
          v.ShiftedMass φ W d B s m J T i x l


variable {p f A z} {u : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem ShiftedChords.marks (h : p.ShiftedChords f A z rates u J)
    (hcut : p.CutPrices f A z J (8*(2*z.σ)) u rates)
    (hsuf : p.Suffix f A z J (8*(2*z.σ)) u rates)
    (hread : p.InteriorRead f A z rates u J)
    (hscan : let v := p.installed f A z J
      ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ x l, j ≤ l → l < i.last → v.valid i x (l+1) →
        v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
        p.NewMark f A i x l)
    (hlast : ∀ᶠ i in Cutoff.approach u, ∀ x,
      (p.installed f A z J).Launches φ W s.half.half m.half.half i x i.last B
        (Outer.threshold φ + 1) rates →
      (p.installed f A z J).LastSegment φ W d B s m J (4*(2*b.B)) i x)
    (hB : 0 < B) (norms : Collar.normalized m) (hη : z.η < 1/512)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hf : MeasuredFamily W φ m u B J A b f)
    (hw : p.FullTop f A z J u)
    (hh : p.Reached u J A f) (ha : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    p.ReturnMarks f A z rates u J := by
  let v := p.installed f A z J
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((v.end_segments φ W d B s m hB norms hs data z.pos hη).and
      (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))))
  filter_upwards [h.2,hscan,hread,p.clock_of_guard f A z u,eventually_ge_atTop k,
    eventually_ge_atTop j₀] with j hj hscan hread hclock hk hj₀
  filter_upwards [hj,hscan,hread,hcut,hsuf,hlast,hclock,hf,hw,hh,hist,b.faces (Seed.copy W 0),
    p.installed_base f A z hf,v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num),
    Seed.sqrt_defect (u := u),terminal_corridor,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)]
    with i htest hmark hprice hcut hsuf hlast hc ⟨t,he,_⟩ ht hstep hhist hface hbase hterm hdef hcorr hi
  intro _ x l hl hv hprev hg hgo
  have hr := hhist.some.ready hface
  have hm := hmark x l hl hv hprev.1 hgo
  have hkl := hk.trans hl
  have harr := hm.arrived hi hkl hv he ha (hstep hi (hkl.trans_lt hv) t he) ctrl hprev.2
  have hd := harr.domain (mem_singleton x)
  have htc := ht t he x hd (harr.first x (mem_singleton x))
  have hs' := hc x (l+1) (Nat.le_succ_of_le hl) hv hg (fun _ => htc.2.2)
  have hp : p.Present f A i x l := fun _ => ⟨t,he,fun _ _ => harr⟩
  have hch := htest hr x l hl hv hprev hg hgo hp hs'
  obtain ⟨hseg,hN⟩ := h₀ l (hj₀.trans hl)
  refine ⟨hm,hseg.shifted hN z.pos hv hcorr hdef (hbase hr) hs' ?_ hch ?_ ?_⟩
  · intro he'
    rw [he'] at hgo
    exact ⟨hterm x hd,hlast x hgo⟩
  · rcases Nat.eq_or_lt_of_le hv with hl'|hl'
    · change l+1 = i.last at hl'
      dsimp only
      rw [hl'] at hgo hs' ⊢
      exact (hsuf x l hkl hl' hgo hp hs').2
    exact hprice x l hl hl' hprev.1 hgo hp hs'
  intro htop hci hx
  rw [htop] at hgo ⊢
  obtain ⟨h₁,h₂⟩ := hcut
  have h₃ := h₂ x l htop hgo hp
  have hh : 0 < 8*(2*z.σ) := by linarith only [z.decay]
  have hle : Real.exp (-(8*(2*z.σ))*scale i.last)/4 ≤
      Real.exp (-(8*(2*z.σ))*scale l) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (scale_mono hv.le) (neg_nonpos.mpr hh.le)))
    linarith only [Real.exp_pos (-(8*(2*z.σ))*scale i.last)]
  exact ⟨le_trans h₁ hle,le_trans h₃ hle⟩

end Batch
end Critical.Shield.Method.Vary
