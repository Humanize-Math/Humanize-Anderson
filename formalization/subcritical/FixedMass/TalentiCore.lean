import FixedMass.SharpSobolev

open MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

def TalentiSmooth4 : Prop :=
  ∀ (u : Coordinates 4 → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
    Real.sqrt sobolevSq * Real.sqrt (∫ x, (u x)^4) ≤
      gradientEnergy4 (fun i x ↦ fderiv ℝ u x (Pi.single i 1))

def talentiWeight (y : Coordinates 4) : ℝ := 1 + ∑ i, (y i)^2

def talentiSeg (R : ℝ) : Set ℝ := Icc (-R) R

def talentiLineMeasure (R : ℝ) : Measure ℝ := volume.restrict (talentiSeg R)

end FixedMass
