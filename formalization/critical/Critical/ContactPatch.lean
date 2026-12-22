import Critical.ContactMass
import Critical.ContactAverage
import Critical.NodeEntry

/-! A scalar jump, compared before any later mask is inspected. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

open Collar Collar.Node Seed

variable {Z : Type} [MeasurableSpace Z] {p : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R₀ h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)
  (T : UnitTorusOperator) (f : UnitTorusL2)

def scoreJump (g : ℝ) :=
  scalarValue T g f (l.sample (Function.update x i true)) v -
  scalarValue T g f (l.sample (Function.update x i false)) v

def localCharge (E : Set UnitTorus) (g V : ℝ) :=
  ExtraLift.localSq E (Cell.probe f) (Cell.damping T g)
    (scalarInverse T g (l.sample x) ω) V

def scoreCost (D δ n g : ℝ) :=
  probeCost f * (Node.multiplier D δ*n^58 * (2*(g^5)⁻¹)^3)

variable {T f}

theorem displaced_score (d : Response φ hε z r w) (u : ℝ) (y : Z)
    (hT : HeatProfile T) (hg : 0 < g)
    (hy : ∀ b : Bool, let a := l.sample (Function.update x i b)
      Response.Line φ hε z r w a v a y g u) :
    Collar.Node.Test (forced l x i v false) (forced l x i v true) ω d.P g (w^2) (g^5)
      u (perturb T g) f |scoreJump l x i y T f g| := by
  have H (b : Bool) : Shifted (forced l x i v b) ω d.P g (w^2) (g^5) u (perturb T g)
      (scalarInverse T g (l.sample (Function.update x i b)) y) := by
    rw [Shifted,Collar.Node.displaced d (forced l x i v b) ω (l.sample (Function.update x i b)) y g u _ (hy b)]
    exact ⟨hT.spec hg _ _,hT.bounded hg _ _⟩
  exact ⟨_,_,H false,H true,hT.change hg f _ _ _⟩

theorem scalar_patch (d : Response φ hε z r w) (hc : Large M D δ n) (hq : SmallBounds M D δ n)
    (hD : 0 ≤ D) (hd : 0 < δ) (h₁ : Ranges M n w r R₀ z E) (h₂ : Rate 8 n δ h g)
    (hG : matrixCube G (1/8))
    (hv : ∀ b : Bool, Ready hG (l.sample (Function.update x i b)) v w D δ)
    (hw : Ready hG (l.sample x) ω w D δ) (hs : speed w ((l.sample x).A ω))
    (he : ExteriorAt l x i v ω z R₀)
    (hr : Reflects ((l.sample x).A ω))
    (ht : HeatProfile T) (hf : unitTorusL2Conjugation f = f)
    (hz : (w^2)⁻¹*(g^5)⁻¹ ≤ Real.exp (5*n)) {V : ℝ} (hV : 0 < V)
    (hh : w^2 = V^2/2)
    (J : ℝ → ℝ) (y : ℝ)
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, ∃ t : Z, J (y+u) = |scoreJump l x i t T f g| ∧
      ∀ b : Bool, let a := l.sample (Function.update x i b)
      Response.Line φ hε z r w a v a t g u) :
    Nonempty (ExtraLift.Collar J y h (localCharge l x ω T f E g V)
      (scoreCost f D δ n g * (V^2)⁻¹)) := by
  have hpos := (Real.exp_pos _).trans_le h₁.lower
  have hp := (mul_pos (zero_lt_one.trans_le h₂.large) hpos).trans_le h₁.center
  have hg := h₂.first
  have hg' : g^5 ≤ 1 := pow_le_one₀ hg.le h₂.last
  have he' : w^2*g^5 ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg _) hg').trans (pow_le_one₀ hpos.le h₁.upper)
  have hh' : (1:ℝ)^2*V^2 = 2*w^2 := by rw [hh]; ring
  unfold scoreCost localCharge
  rw [mul_assoc (probeCost f)]
  refine Nonempty.map (normalize_collar E f _ V g T)
    (patch_below (forced l x i v false) (forced l x i v true) (l.sample x) ω hc hq hd hD
    h₁ h₂ hG (held _ v ω (hv false)) (held _ v ω (hv true)) hw hs
    (same_outside v ω l x _ (he false)) (same_outside v ω l x _ (he true))
    (pow_pos hg 5) hz he' (d.plateau hp h₁.small h₁.inner) d.self (response_real d)
    (ht.source hg f (l.sample x) ω hf) hr hh' (ht.factor hg h₂.last) J y _ ?_ ?_)
  · intro u hu
    obtain ⟨t,ht',h⟩ := hj u hu
    rw [ht']
    exact displaced_score l x i v ω d u t ht hg h
  · have hh₁ : 1 ≤ 2*(g^5)⁻¹ := by
      have := (one_le_inv₀ (pow_pos hg 5)).mpr hg'
      linarith
    rw [estimateAt,hh]
    simpa only [one_pow,mul_one] using (node_fee (d := 1) hd hD hV hh₁ h₂)

end Critical.Trajectory.FirstContact
