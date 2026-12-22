import PaperAlignment.ShapeSweepPlace
import PaperAlignment.VaryEndpointSafe
import PaperAlignment.VaryEndpointLocate
import PaperAlignment.VaryEndpointScore

/-! A physical input for shape interpolation exists in the interior
window for every prescribed centered source mass. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)

open FirstContact

def source (i : Cutoff) (c : ℝ) : Place := (0,Body.entry i c)

theorem entry (base : Frame) {i : Cutoff} {c : ℝ}
    (hi : Record.Corridor i.length i) (hc : |c| ≤ 2*Real.exp (2*i.length)) :
    source i c ∈ domain i.length ∧
    ((physical i.length_pos base).f (source i c)).i = i ∧
    ((physical i.length_pos base).f (source i c)).G = 1 := by
  have hb : (source i c).2.Inside i.length := Body.entry_inside hi hc
  refine ⟨⟨⟨le_rfl,zero_le_one⟩,hb⟩,?_⟩
  rw [frame_eq i.length_pos base hb]
  refine ⟨?_,Body.initial i c⟩
  change Body.cut (Body.entry i c) i.length_pos hb = i
  suffices ∀ a b : Cutoff, a.ε = b.ε → a.strength = b.strength → a = b from
    this _ _ (Body.entry_scale i) (Body.entry_strength (c := c) i)
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl
  rfl

variable {u m : ℝ} {i : ℕ → Cutoff}

theorem source_limit (u m : ℝ) (hi : Tendsto i atTop (Cutoff.approach u)) :
    Tendsto (fun n => physicalLaw φ W (i n) (atMass φ W (i n) m))
      atTop (𝓝 (laws φ W u m)) := by
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  simpa only [Function.comp_def,actual] using ((family φ W u).windowLimit.weak m).comp ht

theorem source_interior (u m : ℝ) (hi : Tendsto i atTop (Cutoff.approach u)) :
    ∀ᶠ n in atTop, Record.Corridor (i n).length (i n) ∧
      |atMass φ W (i n) m| ≤ 2*Real.exp (2*(i n).length) := by
  have hw : VaryEndpoint.Window atTop u i (fun _ => 1) := by
    obtain ⟨hε,hu⟩ := Cutoff.tendsto_iff.mp hi
    refine ⟨hε,.of_forall fun _ a b => by simp [Matrix.one_apply,eq_comm],
      ⟨0,.of_forall fun _ a b => by simp⟩,?_⟩
    simpa only [error,VaryEndpoint.clock,Matrix.det_one,Real.sqrt_one,mul_one,Cutoff.error] using hu
  have hp := family_positive (family φ W u) m
  have ht := (score_cont.tendsto _).comp (source_limit φ W u m hi)
  have hh := ht.eventually (le_mem_nhds (half_lt_self hp))
  have hl := hw.length.eventually (Frame.localize φ W (half_pos hp))
  have hf : ∀ᶠ n in atTop, (Outer.threshold φ + 1)*(i n).variance ≤ 1 := by
    have hg : Tendsto (fun n => (i n).y) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hw.length.eventually (eventually_ge_atTop (2*b)),hw.band] with n hn hb
      linarith only [hn,hb.lower]
    have hv : Tendsto (fun n => (i n).variance) atTop (𝓝 0) := by
      refine ((tendsto_const_nhds (x := 2*Real.pi^2)).div_atTop hg).congr' (.of_forall fun n => ?_)
      symm
      let j := i n
      change (j.strength / Real.sqrt j.length)^2 = _ / (2 * Real.pi^2 * j.length / j.strength^2)
      rw [div_pow, Real.sq_sqrt j.length_pos.le]
      have hm := j.coupling_pos
      have hL := j.length_pos
      field_simp
      ring
    have hv' := hv.const_mul (Outer.threshold φ + 1)
    rw [mul_zero] at hv'
    exact hv'.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hw.frames,hh,hl,hf] with n ⟨p,hp',hpG⟩ hn hloc hn'
  let j := i n
  let c := atMass φ W j m
  have hs : score (laws φ W u m)/2 ≤ score (p.law φ W c) := by
    rw [p.at_one φ W hpG,hp']
    exact hn
  have ha := (hloc p (by rw [hp']) c hs).1.le
  unfold Frame.outerRadius at ha
  have hg : p.g^2 = j.variance := by change p.i.variance = _; rw [hp']
  rw [hg,hp'] at ha
  have hb := ha.trans (div_le_div_of_nonneg_right hn' (sq_nonneg j.ε))
  rw [Seed.inv_sq] at hb
  have hab := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at hab
  refine ⟨hp' ▸ p.band,?_⟩
  change |c| ≤ 2*Real.exp (2*j.length)
  linarith only [hb,hab,Real.add_one_le_exp (2*j.length),j.length_pos]

end Sweep
end Critical.Shape
