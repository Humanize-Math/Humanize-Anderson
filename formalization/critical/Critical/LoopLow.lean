import Critical.LoopPoint
import Critical.LoopClose

/-! The two cubic equations on the original torus. All endpoint
quantities are read from the same observation. No matrix-dependent
finite part, spectral remainder, or bound on b₀−q is an input. -/
noncomputable section
namespace Critical.TwoLoop
open FixedMass Modes
def Endpoint.adjust (p : Endpoint) (B : ℝ) : Endpoint :=
  { p with A := p.D*B
           e := p.U - (p.D*(p.run.time 0 + p.L)+p.D*B-p.D/2)
           hU := by ring }

theorem Endpoint.b_pos (p : Endpoint) : 0 < p.b₀ := by
  rw [p.hlow,show p.q+p.q^2*p.U = p.q*(1+p.q*p.U) by ring]
  exact mul_pos p.hq p.hsmall

namespace Return
variable (m : UnitTorusMollifier) (p : Endpoint) (Q : KineticMatrix)

def contraction := sumZ m (Real.exp (-p.L)) p.microscopicSquare Q

def lower_scalar (c : ℝ) := p.q * (∑' k, covariance m (Real.exp (-p.L)) k *
    cutoffGreenSymbol p.microscopicSquare (matrixSymbol Q k)) - (c-1)

def Low (c K a : ℝ) : Prop :=
  let Z := contraction m p Q
  let M := lower_scalar m p Q c
  ∃ y : ℝ,
    |y-p.microscopicSquare*M| ≤ p.q*(K*a)/24 ∧
    |p.b₀-(p.q+p.q^2*Z+4*p.q*(1-Real.exp (-p.microscopicSquare))*M)| ≤ p.q^2*(K*a)/6 ∧
    |y+p.D/8*p.b₀| ≤ p.q*(K*a)/24

end Return
end Critical.TwoLoop

namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}
open TwoLoop.Return

theorem cubic_of_low {c : ℝ} (hn : 4096^2 ≤ N) (hm : N ≤ e.L) (hd : 0 < δ)
    (hu : δ ≤ 1/100) (hk : 6*(4+|B|) ≤ K) (hw : Window N (Real.exp (e.run.time 0+e.L)))
    (hq : e.q ≤ 64/N) (he : e.D ≤ 1)
    (hz : |contraction m e Q - (e.D*(e.run.time 0+e.L)+e.D*B)| ≤ K*N^(-δ)/6)
    (h : Low m e Q c K (N^(-δ))) :
    (e.adjust B).CubicTest K (N^(-δ)) := by
  have hh : 1 ≤ N := by linarith only [hn]
  have hK : 3 ≤ K := by linarith only [hk,abs_nonneg B]
  have hs := scalar_size (Z := contraction m e Q) hh hd.le hk e.hD he hw
    (by rw [Real.log_exp];exact hz)
  obtain ⟨hl,hk',hzz⟩ := variance_power hn hu (by linarith only [hK]) hq hs
  obtain ⟨y,h₁,h₂,h₃⟩ := h
  refine ⟨⟨y,lower_scalar m e Q c,contraction m e Q,h₁,h₂,h₃,hz⟩,?_,?_⟩
  · exact variance_close (Real.exp_pos _) e.hD he e.b_pos e.hq hl hk' hzz h₁ h₃ h₂
  have hr := (microscopic_time hh hm hu hw).1
  change e.D*Real.exp (2*e.run.time 0) ≤ _
  refine (mul_le_of_le_one_left (Real.exp_pos _).le he).trans (hr.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (zero_le_one.trans hh) (-δ))]

end Critical.Trajectory
