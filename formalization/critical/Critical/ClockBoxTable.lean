import Critical.ClockBoxIntegral

/-! All ten gap patterns of the connected contraction with multiplicities. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}


namespace BoxSum
open Twist
variable {a b c e u w : ℝ}




def polynomial (L P R : ℝ) :=
  10+20*L+20*P+12*R+20*L*P+12*P^2+12*L^2+22*R^2+44*L*R+44*P*R

def shape (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  polynomial (heatLeg G t l) (heatLeg G t k) (heatLeg G t (k+l))

theorem approx (r : Rule G t d) (k : Grid 4) :
    Approx (wt G t) (fun l => gauss G t 1 l * shape G t k l)
      (κ*treesRaw G k t) (864000*d^2) := by
  have h₀ : Mix k (fun _ => 0) 0 0 := by intro l; ext i; simp [point]
  have hL : Mix k id 0 1 := by intro l; simp
  have hP : Mix k (fun _ => k) 1 0 := by intro l; simp
  have hR : Mix k (fun l => k+l) 1 1 := by intro l; ext i; simp [point]
  have h₁ : (0:ℝ)^2 ≤ 1 := by norm_num
  have h₂ : (1:ℝ)^2 ≤ 1 := by norm_num
  have h := (integrated r h₀ h₀ h₁ h₁).scale 10
  have h := h.add ((integrated r h₀ hL h₁ h₂).scale 20)
  have h := h.add ((integrated r h₀ hP h₁ h₁).scale 20)
  have h := h.add ((integrated r h₀ hR h₁ h₂).scale 12)
  have h := h.add ((integrated r hL hP h₂ h₁).scale 20)
  have h := h.add ((integrated r hP hP h₁ h₁).scale 12)
  have h := h.add ((integrated r hL hL h₂ h₂).scale 12)
  have h := h.add ((integrated r hR hR h₂ h₂).scale 22)
  have h := h.add ((integrated r hL hR h₂ h₂).scale 44)
  have h := h.add ((integrated r hP hR h₁ h₂).scale 44)
  simp only [id_eq,(origin G t).1] at h
  convert h using 1
  · funext l; unfold shape polynomial; ring
  · unfold treesRaw; ring
  · norm_num; ring

end BoxSum
end Critical.TwoLoop.Quadrature

