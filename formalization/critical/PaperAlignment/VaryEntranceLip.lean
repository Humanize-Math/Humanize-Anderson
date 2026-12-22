import PaperAlignment.VaryEntranceFace

/-! A Lipschitz bound between the physical entrance readings. The mesh
is extended to the same observation time for every displaced mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceLipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


open Batch
open Trajectory (Chart)
variable {T U : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}
  [StandardBorelSpace Ω] [Nonempty Ω]


set_option maxHeartbeats 1300000 in
theorem first_read_lip (hU : 0 < U)
    (hb : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hT : 4*((3/2)*b.B) < T)
    (hj : b.M < J)
    (hx : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, let f := x n
      ∀ (hn : 0 < (⌊f.i.length⌋₊:ℝ))
      (s₁ : Mesh q.setup (f.i.stopLength 1) (micro (2+1) B f.i)) (c : ℝ),
      let F := firstSample W φ m B f hn s₁
      let R := (3/2)*b.B
      (∀ a : ℝ, |a| ≤ U → c+f.i.width*a ∈ points (b.ends f.i)) →
      (∀ j ≤ s₁.k, ∀ t ∈ s₁.arc j, |heightAt (F c) P j t| < 4*R*f.i.variance) →
      ∀ a : ℝ, |a| ≤ U →
      |m.terminalRead P (F c) - m.terminalRead P (F (c+f.i.width*a))| ≤ 1/2 := by
  obtain ⟨D,hD⟩ := hs q
  have hw : Tendsto (fun n => (x n).i.width * U) l (𝓝 0) := by
    simpa only [Function.comp_def,Cutoff.width,VaryEndpoint.normalize_length,zero_mul] using
      (Cutoff.width_tendsto.comp hx.normalized).mul_const U
  have hw' := hw.const_mul (gateFactor q)
  rw [mul_zero] at hw'
  have hg := hx.variance.const_mul J
  rw [mul_zero] at hg
  have h₀ : 0 < T := by linarith only [hT,b.pos.1]
  have hβ := q.beta
  have hδ := q.setup.pos
  have he := ((VaryEndpoint.Window.clock_ratio hx).sub_const 1).abs
  rw [sub_self,abs_zero] at he
  filter_upwards [hx.width b,hx.root_box,hx.small (by norm_num : (0:ℝ) < 1/16),
    hx.small (by positivity : 0 < 10*q.setup.δ/256),
    he.eventually (ge_mem_nhds (by positivity : 0 < 2*(β/2)/1000)),
    hx.length.eventually (eventually_ge_atTop (1:ℝ)),
    (first_time hx).eventually (eventually_ge_atTop D),
    (first_time hx).eventually (Shield.fits q.setup m.width.B),
    (first_time hx).eventually (data.bounds.end_stage (by norm_num) hb norms),
    hx.length.eventually (data.compare h₀ hT),
    hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos q.beta))),
    hw'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hg.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2+1))]
      with n hi hnear hp hsmallG hsmall hl h₁ h₂ hstage hcompare ht hprice hvar
  intro f hn s₁ c F R hc hstart a ha
  let i := f.i
  obtain ⟨hlo,hhi,_⟩ := gate_clock hl
  have hbox (w : ℝ) (hw : |w| ≤ U) : |c+i.width*w| ≤ 2*Real.exp (2*i.length) :=
    hi _ (hc w hw)
  have hm (w : ℝ) (hw : |w| ≤ U) : |c+i.width*w-1| < J*i.variance/i.ε^2 :=
    box_width φ b i hj (hc w hw)
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have hcm : |c| ≤ 2*Real.exp (2*i.length) := by simpa using hbox 0 hz
  have hc' : |c-1| < J*i.variance/i.ε^2 := by simpa using hm 0 hz
  let p' := Vary.atMass f.initial c hcm
  have htrue : Seed.Principal p'.kinetic := recorded_principal _ hp
  have hst := (hD _ h₁ i hlo hhi f.band.strength).1
  have hfit := h₂ i hlo
  have hclose : |c+i.width*a-c| ≤ i.width*U := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
    exact mul_le_mul_of_nonneg_left ha i.width_pos.le
  let η := i.y*Real.sqrt f.G.det/i.length-1
  have hcapped : Chart.RunsIn W φ (BeforeCap (m := m) P (4*R))
      (2+1) B (i.stopLength 1) i c η f.cube :=
    fun _ _ => Half.all_before (r₁ := s₁) (hn := hn) hstart
  have hprobe (w : ℝ) (hw : |w| ≤ U) :
      Chart.RunsIn W φ (Half.Domain W φ m 2 B J T)
        (2+1) B (i.stopLength 1) i (c+i.width*w) η f.cube := by
    intro hn' s'
    let z' := Vary.atMass p' (c+i.width*w) (hbox w hw)
    have hclose : |c-(c+i.width*w)| ≤ Real.sqrt (β/2) := by
      rw [abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
      exact (mul_le_mul_of_nonneg_left hw i.width_pos.le).trans ht
    have hh := (hcompare p' s' hst hfit htrue hsmall hnear hc'
      (hcapped hn' s') _ (hbox w hw) hclose (hm w hw)).1
    exact ⟨hh,i.length,i.stopLength 1,z',s',hst,hfit,htrue,hm w hw,hsmall,hnear,rfl⟩
  obtain ⟨_,_,_,_,_,_,hready,hread⟩ := hstage (i := i) (x := η) f.cube hn s₁
    hlo hhi hsmallG htrue (hsmall.trans (by linarith only [hβ]))
  have hread' (w : ℝ) (hw : |w| ≤ U) :=
    hread (c+i.width*w) ((hm w hw).le.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _)))
      (hprobe w hw)
  have hread₀ := hread' 0 hz
  rw [mul_zero,add_zero] at hread₀
  exact (hready.reading_lip hread₀ (hread' a ha)).trans
    ((mul_le_mul_of_nonneg_left hclose (by unfold gateFactor; have := q.setup.loss.pos; positivity)).trans hprice)

end Critical.Shield.Method.Vary.MatrixStart
