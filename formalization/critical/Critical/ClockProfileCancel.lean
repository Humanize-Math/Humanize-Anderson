import Critical.ClockProfileGround

/-! The affine first profile cancels both the scalar source and its first correction. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward

def coeff (i : ℝ) := (-6+3*Real.log (3/2))*i^2

def corr (i b T : ℝ) := coeff i*b + (3/2*i)*T

def residual (i a b T : ℝ) := a+i-corr i b T

def target (i b T : ℝ) := 2*i - 2*corr i b T - 10*b*i^2

def velocity (i a b : ℝ) := 2-b*(6*a+10*i)

def source (i a b T J U R v h : ℝ) :=
  v-target i b T - (2*h*a) - (b*(6*a+10*i))*corr i b T -
    b*a*(J-16*i) - coeff i*(b^2*(J+8*a)) - (3/2*i)*(b*U+R)

def scalar (r : v.Retained) (j : ℕ) (G : KineticMatrix) (i t : ℝ) :=
  residual i (α r j G t) (B r j G t) (T r j G t)

def main (r : v.Retained) (j : ℕ) (G : KineticMatrix) (i t : ℝ) :=
  velocity i (α r j G t) (B r j G t)

def forcing (r : v.Retained) (j : ℕ) (G : KineticMatrix) (i t : ℝ) :=
  source i (α r j G t) (B r j G t) (T r j G t) (J r j G t) (U r j G t)
    (trace G (fun k => meanProduct r j k t)) (density r j G t) (radiusTime t)

theorem corr_eq {b : ℝ} (hb : 0 < b) (i S : ℝ) :
    corr i b S = b*integratedAlpha i (S/b) := by
  rw [integratedAlpha_eq,alphaOne_eq,corr,coeff]
  field_simp
  ring

theorem scalar_eq (hb : 0 < B r j G t) :
    scalar r j G i t =
      α r j G t - (-i + B r j G t*integratedAlpha i (T r j G t/B r j G t)) := by
  rw [scalar,residual,corr_eq hb]
  ring

theorem algebra {a b T J U R v h : ℝ} (hb : 0 < b) :
    alphaDrift a b J v h - (coeff i*(b^2*(J+8*a)) +
      (3/2*i)*(b*(U+b*(R/b^2)))) =
      velocity i a b * residual i a b T + source i a b T J U R v h := by
  unfold alphaDrift velocity residual source target
  field_simp
  ring

theorem derivative [IsProbabilityMeasure μ] (h : Valid r j)
    (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hb : 0 < B r j G t) :
    HasDerivAt (scalar r j G i)
      (main r j G i t*scalar r j G i t+forcing r j G i t) t := by
  have hh := ((h.alpha_deriv ht ha hg hb).add_const i).sub
    (((h.scalar_deriv ht hg hb).const_mul (coeff i)).add
      ((h.kinetic_deriv ht hb).const_mul (3/2*i)))
  convert hh using 1
  exact (algebra (i:=i) (a:=α r j G t) (T:=T r j G t) (J:=J r j G t) (U:=U r j G t)
    (R:=trace G (fun k => meanProduct r j k t)) (v:=density r j G t) (h:=radiusTime t) hb).symm

theorem continuous [IsProbabilityMeasure μ] (h : Valid r j)
    (ha : v.p.a.ω = matrixSymbol G)
    (hl : r.logRadius j ≤ a) (hu : d ≤ r.logRadius (j+1))
    (hb : ∀ t ∈ Icc a d, 0 < B r j G t) :
    ContinuousOn (scalar r j G i) (Icc a d) := by
  have he := Icc_subset_Icc hl hu
  have hs := (h.scalar_cont G).mono he
  have ht := (trace_cont G (F := M r j) (fun k => (h.cont k).1)).mono he
  have hz : Continuous ground := by unfold ground radiusTime; fun_prop
  have hh := (hz.continuousOn.mul ((h.cont 0).1.mono he)).div hs
    (fun t ht => (hb t ht).ne')
  unfold scalar residual corr
  rw [alpha_ground ha]
  exact (hh.add continuousOn_const).sub
    ((continuousOn_const.mul hs).add (continuousOn_const.mul ht))

end Backward
end Critical.TwoLoop.Physical
