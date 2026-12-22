import PaperAlignment.VaryEndpointMeterRead
import PaperAlignment.WaveFinal

/-! A calibrated physical measurement on each sufficiently deep record yields
a quantitative recovery theorem for the limit of the original laws. -/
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


open Single
variable [StandardBorelSpace Ω] [Nonempty Ω] {ν : Law}

def Calibrated (ν : Law) (t : ℝ) : Prop :=
  ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∃ z : Record.Box,
    let p := z.point k 2 (by norm_num)
    Allowed W φ a.m a.B a.J a.A (scale k) p ∧
    dist (lawHomeo.symm ν) (coarse φ W k z) ≤ Real.exp (-(α/2)*scale k) ∧
    ∃ w : a.Point k p,
      let v := w.v.fixedVariance (Shield.law P)
      let G := w.v.fixedTensor (Shield.law P)
      let y := centerClock G v
      matrixCube G (1/32) ∧ 1 ≤ y ∧
      |Waves.clock y - 2*Single.beta j*scale k - t| ≤ D*scale k^(-δ)

theorem rate {t : ℝ}
    (hloss : ∀ᶠ k in atTop, ∀ μ ρ : Law,
      Paper.BL.ld μ ρ ≤ Real.exp (-(α/2)*scale k) →
      lossPrice j k * Paper.BL.ld μ ρ ≤ 1/scale k) (ht : a.Calibrated ν t) :
    ThetaRate ν (Waves.theta j) t := by
  obtain ⟨D,δ,hd,h⟩ := ht
  let A := 4*Real.pi^2/Single.beta j
  let R := 2592*(directions.card:ℝ)*3 + |D|
  let s : Waves.Bounds := ⟨9,cost (A+1) 1 1 1,R,δ,δ,
    by norm_num,by unfold R; positivity,hd,hd⟩
  have hr : 2592*(directions.card:ℝ)*3 ≤ s.R := le_add_of_nonneg_right (abs_nonneg _)
  have he := record_priced_test W φ a.m 2 a.B a.g.moving a.g.profiles s A le_rfl hr
  refine ⟨s.price+s.R,δ,δ,hd,hd,?_⟩
  filter_upwards [h,hloss,a.compared,he,clock_window j (D:=D) (t:=t) hd]
    with k hk hl hu hp hw
  obtain ⟨z,hz,hν,w,hG,hy,hc'⟩ := hk
  let p := z.point k 2 (by norm_num)
  have hld := hl ν (p.law φ (Seed.copy W 0)) (by
    rw [MatrixStart.copied_law]
    apply (Paper.BL.le_iff _ _).mpr
    intro f hf
    have hm : BLControl lawHomeo := ScaledLP.BL
    have h₀ := hm (lawHomeo.symm ν) (lawHomeo.symm (p.law φ W)) f hf.cont hf.1 hf.2
    rw [lawHomeo.apply_symm_apply,lawHomeo.apply_symm_apply] at h₀
    exact h₀.trans hν)
  obtain ⟨K,hK,hρ,hread⟩ := hu z hz w
  obtain ⟨hlo,hup⟩ := hw hG hy hc'
  have hclock : D*scale k^(-δ) ≤ s.R*s.slow k := by
    have hh : D ≤ s.R := (le_abs_self D).trans (le_add_of_nonneg_left (by positivity))
    have hn := scale_pos k
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg hn.le (-δ))) s.hR)
  have htest := hp _ w.r w.h w.ht w.hp w.hd w.w w.hw w.v hK hρ hread hlo hup hG
    (hc'.trans hclock) hld
  rw [add_assoc]
  exact s.finite j k t htest

end Critical.Trajectory.Chart.MatrixMeter
