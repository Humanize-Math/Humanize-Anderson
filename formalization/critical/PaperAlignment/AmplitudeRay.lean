import PaperAlignment.AmplitudeChart
import PaperAlignment.PhysicalRay

/-! Transform a line in (L,c,q,d) into a differentiable curve in the
coordinates used by the affine comparison bounds. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}
open Trajectory

variable {u : ℝ} {v a : Body} {L V : ℝ}

def massSpeed (c d u : ℝ) (v : Body) := (-v.1-u*c)/d
def varianceSpeed (q d u : ℝ) (v : Body) := (-2*Real.sqrt q*v.2.1-2*q*u)/d

def scalarPath (a : Body) (L c q d u : ℝ) (v : Body) (h : ℝ) : StripPoint :=
  (-(L+h),state (c+h*massSpeed c d u v) (q+h*varianceSpeed q d u v) (d+h*u),a)

theorem path_zero (a : Body) (L c q d u : ℝ) (v : Body) :
    scalarPath a L c q d u v 0 = (-L,state c q d,a) := by
  simp [scalarPath]

theorem path_deriv (hd : 0 < d) (hq : 0 < q)
    (hv : v.2.2 = (-u) • scalarLine) :
    HasDerivAt (scalarPath a L c q d u v) (-direction v) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hc := (h.mul_const (massSpeed c d u v)).const_add c
  have hq' := (h.mul_const (varianceSpeed q d u v)).const_add q
  have hd' := (h.mul_const u).const_add d
  have hm := hd'.mul hc
  have hg := hd'.mul (hq'.sqrt (by simp [hq.ne']))
  have he := (hd'.sub_const 1).smul_const scalarLine
  have hl := (h.const_add L).neg
  have h₁ : u*c + d*massSpeed c d u v = -v.1 := by
    unfold massSpeed
    field_simp
  have h₂ : u*Real.sqrt q + d*(varianceSpeed q d u v / (2*Real.sqrt q)) = -v.2.1 := by
    have hr := Real.sqrt_pos.mpr hq
    unfold varianceSpeed
    field_simp
    linear_combination 2*u*d*(Real.sq_sqrt hq.le)
  have hv' : -v = (-v.1,-v.2.1,u • scalarLine) := by
    change (-v.1,-v.2.1,-v.2.2) = _
    rw [hv,neg_smul,neg_neg]
  simpa only [one_mul,one_smul,zero_mul,add_zero,scalarPath,state,direction,
    Prod.neg_mk,neg_zero,h₁,h₂,hv'] using
    hl.prodMk ((hm.prodMk (hg.prodMk he)).prodMk (hasDerivAt_const (0:ℝ) a))

theorem scalar_pointtest {X : Type*} [PseudoMetricSpace X] {F : StripPoint → X}
    (hd : 0 < d) (hq : 0 < q) (hv : v.2.2 = (-u) • scalarLine)
    (hl : NearLip F (-L,state c q d,a))
    (h : LocalRay F (-L,state c q d,a) (direction v) V) :
    Filter.limsup (fun t : ℝ =>
      dist (F (scalarPath a L c q d u v t)) (F (-L,state c q d,a)) / |t|) (𝓝[≠] 0) ≤ V := by
  have hu := LocalRay.curve (F:=F) (V:=V)
    (by rw [path_zero]; exact h.backward) (by rw [path_zero]; exact hl)
    (path_deriv (a:=a) (L:=L) (c:=c) hd hq hv)
  rwa [path_zero] at hu

#print axioms scalar_pointtest
end Critical.Amplitude
