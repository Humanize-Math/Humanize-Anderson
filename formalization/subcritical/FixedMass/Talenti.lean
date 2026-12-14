import FixedMass.TalentiTransport
import FixedMass.TalentiBoxBound
import FixedMass.TalentiLimit
import FixedMass.TalentiWeak

/-!
# Four-dimensional Sobolev inequality with the Aubin–Talenti constant

On a source box take v = √(u² + a²), and transport the density v⁴ to a
multiple of (1 + |y|²)⁻⁴ on a target box. The diagonal derivatives of the
triangular transport suffice for AM–GM and coordinatewise integration by
parts. Removing a first makes the face terms vanish. Exhausting the target
then gives the constant from the integrals π²/6 and π²/2. Expanding cutoffs
and convolution give the inequality for the weak gradient of v9, §1.2.
-/

open MeasureTheory PAM4D

namespace FixedMass

theorem talenti_box_bound : TalentiBoxBound :=
  talentiBoxBound_of_transport (fun hR hS f g hf hg hf' hg' ↦
    exists_talentiTransport hR hS f g hf hg hf' hg')

theorem talenti_smooth_four : TalentiSmooth4 :=
  talentiSmooth_of_box talenti_box_bound

/-- This discharges the exact Sobolev input used in the ordinary and
marked profile estimates, with no external analytic premise. -/
theorem talenti_sharp_sobolev_four : TalentiSharpSobolev4 :=
  talenti_of_smooth_compact talenti_smooth_four

/-- Explicit weak H¹ statement, with the normalization in the manuscript. -/
theorem sobolev_four_of_weak_gradient (u : Coordinates 4 → ℝ)
    (du : Fin 4 → Coordinates 4 → ℝ)
    (hu : MemLp u 2 volume) (hdu : ∀ i, MemLp (du i) 2 volume)
    (hweak : hasWeakGradient4 u du) :
    MemLp u 4 volume ∧
      Real.sqrt (32 * Real.pi ^ 2 / 3) * Real.sqrt (∫ x, (u x)^4) ≤
        ∑ i, ∫ x, (du i x)^2 :=
  talenti_sharp_sobolev_four u du hu hdu hweak

end FixedMass
