import Critical.SpatialRestartTiltMassTerms

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Drift
open LinearFlow.Meter.Trace
open Shield.Alarm.Mass (continuum)
variable {b v : ℝ}

theorem contact_price (h : line μ V 0 0 = central b v σ) (hs : 0 < σ)
    (a : RealAxis.HeatSymbol) (L : Coordinates.Kinetic) (t : ℝ) :
    let d := freeHeatSymbol (radiusTime t) (a.ω 0)
    let w := d*(radiusTime t*(Z μ V 0).re) + massModel b
    let u := d*(radiusTime t*((Feed.B μ V 0).re / σ)) + massTilt b v L
    contact μ a V t + 8*continuum*b^2 = 8*b*w ∧
    contactMark μ a V t σ + 16*continuum*b*v - 3*trMark L*continuum*b^2 = 8*v*w + 8*b*u := by
  intro d w u
  have hb : plain μ V 0 0 = (b:ℂ) := congrArg Prod.fst h
  have hv : marked μ V 0 0 = (σ:ℂ)*v := congrArg Prod.snd h
  unfold contact contactMark vertex
  rw [hb,hv,coeff,multiplier]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.add_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  dsimp only [u,w,d,massModel,massTilt]
  constructor
  · ring
  field_simp
  ring

theorem products (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (ht : radiusTime t ≤ 1/N)
    (h : line μ V 0 0 = central (base μ V) (mark μ V σ) σ)
    (hb : |base μ V| ≤ 1/(H)^99) (hv : |mark μ V σ| ≤ 1/(H)^39)
    (hz : |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤ 4*cornerCost N r t 75)
    (hm : |radiusTime t*((Feed.B μ V 0).re / σ) + massTilt (base μ V) (mark μ V σ) L| ≤
      4*cornerCost N r t 14) (a : RealAxis.HeatSymbol) :
    Products μ a V t σ L (residual N r t/8) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have h₀ : |massModel (base μ V)| ≤ 3*(1/(H)^99) :=
    ((mass_model_price _).trans hb).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₁ : |massTilt (base μ V) (mark μ V σ) L| ≤ 3*(1/(H)^39) := by
    refine (mass_tilt_price hl _ _).trans ?_
    have he := hb.trans (cheaper hn (by decide : 39 ≤ 99))
    linarith only [he,hv]
  have h₂ := attenuate hn ht h₀ (by decide : 75+1 ≤ 99) hz a
  have h₃ := attenuate hn ht h₁ (by decide : 14+1 ≤ 39) hm a
  obtain ⟨hp,hq⟩ := contact_price h hs a L t
  refine ⟨?_,?_⟩
  · rw [hp]
    have he := absorb hn hb h₂ (by decide : 105 ≤ 99+75)
    linarith only [he,abs_nonneg (8*base μ V*
      (freeHeatSymbol (radiusTime t) (a.ω 0)*(radiusTime t*(Z μ V 0).re)+massModel (base μ V)))]
  rw [hq]
  exact (abs_add_le _ _).trans ((add_le_add (absorb hn hv h₂ (by decide : 105 ≤ 39+75))
    (absorb hn hb h₃ (by decide : 105 ≤ 99+14))).trans_eq (by ring))

end Drift

end Critical.Tangent.Cubic.Feed.Scalar

