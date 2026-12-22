import PaperAlignment.CommonPhiWalkPhysical
import PaperAlignment.CommonPhiWalkWindow
import PaperAlignment.CommonPhiBandLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}


/-- The remaining band need only be bounded after a fixed positive
multiple of sqrt(n) in the logarithmic radial variable. -/
def WalkSecondLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ c₀ : ℝ, 0 < c₀ →
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).BandSecondAt (terminalFace a)
            (expense m' (sourceExponent m')) J η (Real.exp (c₀*Real.sqrt n)) i.ε

omit [Nonempty Ω] in
theorem WalkSecondLimit.band (hA : 0 ≤ A) (hC : 0 ≤ Cₘ) (hJ : 1 ≤ J)
    (h : WalkSecondLimit W φ m A x₀ Cₘ J hB d₀) :
    BandSecondLimit W φ m A x₀ Cₘ J hB d₀ := by
  intro η hη
  let d := 10*q.setup.δ
  let V := AnchorSite.walkPrice q A Cₘ
  have hd : 0 < d := mul_pos (by norm_num) q.setup.pos
  have hv : 0 ≤ V := by
    have hg := q.setup.ratio
    unfold V AnchorSite.walkPrice
    positivity
  let K := d*η/(V+1)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨c₀,hc₀,ht⟩ := PhiPlane.scale_window q hk
  have hu := h η hη c₀ hc₀
  filter_upwards [hu] with b hb
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with B hB' hB₀
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hB',ht B hB₀] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' hR S hs
  by_cases hx : Real.exp (c₀*Real.sqrt n)*i.ε^2 < a.grid.t (j+1)
  · exact hn a i c Gₐ M' hsite p j hj hj' hx hs
  have hy := hn' (a:=a) (i:=i) hsite.1.1 hj' (not_lt.mp hx)
  refine le_trans (b:=η) ?_ (le_add_of_nonneg_left (sub_nonneg.mpr hJ))
  apply le_of_mul_le_mul_left _ hd
  refine (p.walk_band hsite hj hj' hA hB₀ hC).trans ?_
  have hN : 0 < (n:ℝ) := a.pos
  refine (mul_le_mul_of_nonneg_right hy (div_nonneg hv hN.le)).trans ?_
  change K*(n:ℝ)*(V/n) ≤ _
  rw [mul_assoc,mul_div_cancel₀ _ hN.ne']
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hk.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

end Delayed
end Critical.Shield.Prescribed
