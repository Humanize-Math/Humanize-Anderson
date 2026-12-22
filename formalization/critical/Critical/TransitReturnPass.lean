import Critical.TransitReturnMark
import Critical.TransitResetJoin
import Critical.TransitEntrance
import Critical.TransitEndPath

/-! The retained readings and the reset estimate apply to a returning
branch as soon as the next scalar mark is known to satisfy the cap. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitReturnPassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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



theorem registered_adjacent {L D c : ℝ} (h : (p.installed f A z J).Adjacent i x j L D c) :
    (p.registered f A z J).Adjacent i x j L D c := by
  obtain ⟨e,g,t,he,hg,me,mg,htime,hpart,hread⟩ := h
  exact ⟨e,g,t,⟨he.length,he.coefficient,he.variance⟩,⟨hg.length,hg.coefficient,hg.variance⟩,
    me,mg,htime,hpart,hread⟩

variable {p f A z} {u : ℝ} {rates : Contact.Rates}

theorem ReturnMarks.passes (h : p.ReturnMarks f A z rates u J)
    (hr : r.δ < 1/4) (hj : b.M < J) (ha : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hh : p.Reached u J A f)
    (htop : p.FullTop f A z J u)
    (hreads : p.RetainedReads f A u) (hp : p.OuterReads f A u J)
    (hkeep : p.RetainedSites f A u J)
    {C : ℝ} (hc : 0 ≤ C)
    (hreal : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J b.B N Z C α r) :
    ∃ D : ℝ, 7 ≤ D ∧ p.ReturnPass f A z rates u J D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hreal
  have hC : 7 ≤ C+33*r.K := by linarith only [hc,r.size]
  refine ⟨C+33*r.K,hC,r.outerCost,r.δ,r.c,r.outer_one,r.power,hr,r.rate,?_⟩
  filter_upwards [h,eventually_ge_atTop k,scale_tendsto.eventually (eventually_ge_atTop N),
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j h₁ hk hsize hpos
  filter_upwards [h₁,hf,hh,htop,hreads,hp,hkeep,entry_valid b s.beta hj u,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)]
    with i htest ⟨t,he,_⟩ hw htop' hpair houter hsites hentry hi
  intro hs x l hl hv hprev hg hgo
  have hkl := hk.trans hl
  have hki := hkl.trans_lt hv
  have hn : i.last-l < i.last+1-k := by omega
  have hstep := hw hi hki t he
  obtain ⟨hmark,hline⟩ := htest hs x l hl hv hprev hg hgo
  have harr := hmark.arrived hi hkl hv he ha hstep ctrl hprev.2
  have hd := harr.domain (mem_singleton x)
  have hlo : Trajectory.Body.Safe d.s.β J (scale l) (p.vertexState i x l) := by
    have hh := (hstep _ hn x harr).1
    rw [p.vertex_interior hi hki _ hv,← dyadic_index hv,show i.last+1-l=i.last-l+1 by omega]
    exact hh
  have hclear : p.Cleared z J i x l := by
    refine ⟨hlo,fun _ => ?_⟩
    have ht := htop' t he x hd (harr.first x (mem_singleton x))
    exact ⟨ht.1,ht.2.1⟩
  have hup (hlt : l+1 < i.last) : p.Cleared z J i x (l+1) :=
    ((p.installed_next f A z hlt).mp hprev.1).1
  have hlarge := hpos.trans (scale_mono hl)
  refine ⟨⟨(p.installed_next f A z hv).mpr ⟨hclear,hprev.1⟩,fun _ => ⟨t,he,fun _ _ => harr⟩⟩,
    p.registered_adjacent f A z ?_,hline.relax hC,?_⟩
  · rcases Nat.eq_or_lt_of_le hv with ht|ht
    · have h1 : i.last-l = 1 := by omega
      rw [h1] at harr
      exact houter hi hki t he x harr z l ht
    have ht' := p.read_dyadic f A z hi hkl ht hlo (hup ht).1
      (hpair hi hki t he _ hn x harr)
    exact ht'.increase (zero_le_one.trans r.basic.1) r.outer_ge hlarge r.power
  refine p.law_resets f A z hi hkl hv (hentry x hd).toInside hclear hup ?_
    hlarge hc (hN _ (hsize.trans (scale_mono hl)))
  intro g n hn hn'
  exact hsites hi hki t he n hn' x (harr.earlier hn)

end Batch
end Critical.Shield.Method.Vary
