import PaperAlignment.VaryEndpointMeterPoint

/-! Physical clock calibration on a limiting array of genuine matrix records. -/
noncomputable section
namespace Critical.Trajectory.Chart.MatrixMeter
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Waves
open Reset Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α u : ℝ} {j : ℕ} (a : MatrixMeter φ W α j)
variable {k : ℕ} {p : Record.Point (scale k) 2}

open Trajectory.Body

variable [StandardBorelSpace Ω] [Nonempty Ω] {r : Rules} {ν : Law}

theorem native_rate (h : TunedLimit φ W a.m a.B a.J a.A α u r ν) :
    ∃ C η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∃ z : Record.Box,
      let p := z.point k 2 (by norm_num)
      Allowed W φ a.m a.B a.J a.A (scale k) p ∧
      matrixCube p.G (4*r.accumulated/scale k) ∧
      dist (lawHomeo.symm ν) (coarse φ W k z) ≤ Real.exp (-(α/2)*scale k) ∧
      ∃ w : a.Point k p, a.Active w ∧
        let y := centerClock (a.nativeTensor w) (a.nativeVariance w)
        1 ≤ y ∧
        |Waves.clock y - 2*Single.beta j*scale k - (u+Shape.correction φ)| ≤
          C*scale k^(-η) := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  obtain ⟨D,δ,hδ,hwave⟩ := recorded_waves (by norm_num : (0:ℝ) ≤ 2) rfl a.seeds hd a.hr
  have hr : 0 < 4*r.accumulated := mul_pos (by norm_num) r.positive
  obtain ⟨B,hB,hcoef⟩ := WaveRow.finite_control φ hr
  let η := min δ (min r.δ 1)
  let F := clockCost r.accumulated r.δ + 1
  refine ⟨|D|+|F|+|B|,η,lt_min hδ (lt_min r.power zero_lt_one),?_⟩
  filter_upwards [h,hwave,hcoef,a.available,scale_tendsto.eventually
    (wave_reference W φ a.m (L:=2) (B:=a.B) a.s.beta),scale_tendsto.eventually
    (eventually_ge_atTop ((4*r.accumulated)^2))] with k hk hw hc ha hv hn
  obtain ⟨z,hz,hg,hc',hν⟩ := hk
  let p := z.point k 2 (by norm_num)
  have hsmall : matrixCube p.G (1/Real.sqrt (scale k)) := by
    intro i l
    have hpos := scale_pos k
    refine (hg i l).trans ?_
    rw [div_le_div_iff₀ hpos (Real.sqrt_pos.mpr hpos),one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hn) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hpos.le)
  have hp := ha p
  let b := hp.layers.1
  obtain ⟨g⟩ := b.grid_exists
  have hh : Half.Domain W φ a.m 2 a.B a.J a.A (Tilt.course W φ a.m p g b p.c) := by
    unfold Tilt.course
    rw [p.size.length]
    exact hz.2.2 b.good.2.1.1 g
  have hpr := principal_of_valid a.d a.s p ⟨hz.1,hz.2.1⟩
  obtain ⟨l,hl,hy,h₀,h₁⟩ := hw z g b hp.range.grid.fits hpr hsmall hz.2.1 hh
  let y := g.onArc hl.le hy
  have hs : y.s = 2*a.d.s.β*scale k := by
    change -(-2*a.d.s.β*scale k) = _
    ring
  obtain ⟨v,hv'⟩ := hv p g b hp.range.grid.fits hpr hd.close y hsmall
  let w : a.Point k p :=
    ⟨g,b,hp.range.grid.fits,hpr,hd.close,y,hs,hh,hsmall,v,hv'⟩
  have he := a.native_clock w
  have hu : -w.w.s = -2*a.d.s.β*scale k := neg_neg _
  rw [hu] at he
  refine ⟨z,hz,hg,hν,w,⟨hl,?_⟩,?_⟩
  · rw [hu]; exact hy
  dsimp only
  rw [← he,← a.hβ]
  refine ⟨h₀,?_⟩
  have hY := h₁.trans (WaveRow.row_price (show η ≤ δ from min_le_left _ _) k)
  have hT := hc'.trans (WaveRow.row_price
    (show η ≤ r.δ from (min_le_right _ _).trans (min_le_left _ _)) k)
  have hf := hc p.G hg
  rw [div_eq_mul_inv,← Real.rpow_neg_one] at hf
  have hF := hf.trans (WaveRow.row_price
    (show η ≤ 1 from (min_le_right _ _).trans (min_le_right _ _)) k)
  rw [add_mul,add_mul]
  change |couplingClock (physicalClock P p.G (Tilt.course W φ a.m p g b p.c) l
    (-2*a.d.s.β*scale k)) - 2*a.d.s.β*scale k - (u+Shape.correction φ)| ≤ _
  refine (abs_sub_le _ (couplingClock (p.i.y*Real.sqrt p.G.det) - scale k +
    Trajectory.paperCoefficient φ (entries p.G)) _).trans ?_
  rw [add_assoc]
  refine add_le_add hY ?_
  rw [show couplingClock (p.i.y*Real.sqrt p.G.det) - scale k +
    Trajectory.paperCoefficient φ (entries p.G) - (u+Shape.correction φ) =
    (couplingClock (p.i.y*Real.sqrt p.G.det) - scale k-u) +
    (Trajectory.paperCoefficient φ (entries p.G)-Shape.correction φ) by ring]
  exact (abs_add_le _ _).trans (add_le_add hT hF)

end Critical.Trajectory.Chart.MatrixMeter
