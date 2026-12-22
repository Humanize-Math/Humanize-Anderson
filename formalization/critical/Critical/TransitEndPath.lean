import Critical.TransitFinalTests
import Critical.AlarmOffFixed

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


variable {q φ W d B s m} {u : ℝ}

theorem ReturnLine.relax {j l : ℕ} {a b : Record.Box} {F : ℝ → ℝ} {N x y C : ℝ}
    (h : q.ReturnLine φ W d B s m j l a b F N x y 7)
    (hc : 7 ≤ C) (hn : 0 < N) : q.ReturnLine φ W d B s m j l a b F N x y C := by
  obtain ⟨⟨hl,D,hd,hm⟩,hx,hy⟩ := h
  refine ⟨⟨hl,D,hd,hm.mono ?_⟩,hx,hy⟩
  intro c hh he
  have := s.beta
  have := scale_pos l
  have := scale_pos j
  exact (hh he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) (by positivity))
    (by positivity))

theorem ReturnLines.relax {i : Cutoff} {x C : ℝ} {j : ℕ}
    (h : q.ReturnLines φ W d B s m i x j 7) (hc : 7 ≤ C) :
    q.ReturnLines φ W d B s m i x j C :=
  ⟨h.1.relax hc (scale_pos _),h.2.1.relax hc (scale_pos _),
    fun he => (h.2.2 he).relax hc i.length_pos⟩

theorem DirectSteps.guarded (h : q.DirectSteps φ W d B s m u R)
    (hs : q.SinglePath u) (hr : 0 < R) :
    q.guarded.DirectSteps φ W d B s m u R := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hs.guard hr] with j hj hg
  filter_upwards [hj,hg] with i hi hg hready b hb x hx
  obtain ⟨h₀,h₁⟩ := hi hready b hb hx
  refine ⟨⟨h₀,Guard.last ..⟩,?_⟩
  intro l hjl hli hv hm
  obtain ⟨ha,hb',hc⟩ := h₁ l hjl hli hv.1 hm
  exact ⟨⟨ha,hg b hb l hjl hli.le⟩,hb',hc⟩

variable (q φ W d B s m)

/-- The direct lines already carry both derivative estimates. Increasing
their budget allows the same constant to pay for each reset. -/
theorem direct_continuation {b : MassBox φ}
    (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hdec : 0 < q.massRate) (hη : 0 < q.η)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History b (Seed.copy W 0) i))
    (steps : ∀ U, 0 < U → q.DirectSteps φ W d B s m u U)
    (he : ∀ U : ℝ, 0 < U →
      ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ a : ℝ, |a| ≤ U → ∀ l, j ≤ l → l ≤ i.last →
        q.ExactAt φ W d B s m l (q.record i ((q.plan i).base+i.width*a) l)) :
    q.Continuation φ (Seed.copy W 0) u := by
  refine ⟨hr,hs,hdec,hη,⟨b,hist.mono fun _ h _ => h⟩,
    q.trackDirections φ W d B s m (q.radialChoice d B s) (q.align φ W d B s m),?_⟩
  intro U hU
  obtain ⟨C,hC,hh⟩ := steps U hU
  obtain ⟨k',hk'⟩ := eventually_atTop.mp (reading_budget s.beta hC hdec)
  refine ⟨C,by linarith only [hC],?_⟩
  filter_upwards [hh,eventually_ge_atTop k',he U hU,scale_tendsto.eventually
    (eventually_ge_atTop (1:ℝ))] with j hj h₀ he' h₁
  filter_upwards [hj,he'] with i hi ht hready a ha x hx
  obtain ⟨hlast,hstep⟩ := hi hready a ha hx
  refine ⟨hlast,?_⟩
  intro l hl hv hw hshift
  obtain ⟨hvalid,hline,hreset⟩ := hstep l hl hv hw hshift
  have he₀ := ht 0 (by rw [abs_zero]; exact hU.le)
  rw [mul_zero,add_zero] at he₀
  refine ⟨hvalid,?_,hreset⟩
  exact (hline.relax hC).radii (fun n hn hn' => he₀ n (hl.trans hn) (hn'.trans hv))
    (fun n hn hn' => ht a ha n (hl.trans hn) (hn'.trans hv))
    (hk' l (h₀.trans hl)) (by linarith only [hC]) (h₁.trans (scale_mono hl))

end Critical.Trajectory.Chart

