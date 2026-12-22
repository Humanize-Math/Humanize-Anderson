import PaperAlignment.CommonPhiVaryGlue
import PaperAlignment.CommonPhiVaryRoom
import PaperAlignment.CommonPhiVaryWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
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

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

def viable (a : Gauge W φ m B n) (C θ E : ℝ) (d : ℕ) : Set Args :=
  {z | ∃ (i : Cutoff) (x : State) (Gₐ : KineticMatrix) (p : AnchorSite a i x Gₐ),
    (∀ l k, Gₐ l k = Gₐ k l) ∧ |i.y*Real.sqrt Gₐ.det/i.length-1| ≤ 1/4 ∧ z = (AnchorSite.parameters i x,AnchorSite.coordinates Gₐ) ∧
    p.MovingDirection C θ E d}

private theorem good_rates {i : Cutoff} {x : State}
    (p : AnchorSite a i x Gₐ) (hC : 0 ≤ C)
    (hsym : ∀ l k, Gₐ l k = Gₐ k l) (hr : |i.y*Real.sqrt Gₐ.det/i.length-1| ≤ 1/4)
    (hv : |v.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n)
    (hb : |v.2.1 + coefficient Gₐ * (x.2.1^2)^2| ≤ Tangent.cost C*(x.2.1^2)^2*n^(-1/200:ℝ))
    (hm : ‖v.2.2‖ ≤ 184*(1+C)*x.2.1^2*n^(-1/200:ℝ)) :
    ∀ᶠ y in 𝓝 (AnchorSite.parameters i x,AnchorSite.coordinates Gₐ),
      slope v ∈ Rates n θ (enlarged C) y := by
  have he : G (0,0,AnchorSite.coordinates Gₐ) = Gₐ := center_matrix (i:=i) (c:=0) hsym
  have hd : Real.sqrt (G (0,0,AnchorSite.coordinates Gₐ)).det ≠ 0 := by
    rw [he]
    intro hh
    rw [hh,mul_zero,zero_div,zero_sub,abs_neg,abs_one] at hr
    norm_num at hr
  refine rates_near (z:=(AnchorSite.parameters i x,AnchorSite.coordinates Gₐ)) (v:=v)
    hC a.pos (sq_pos_of_pos p.interior.coupling) hd hv ?_ hm
  change |v.2.1 + coefficient (G (0,0,AnchorSite.coordinates Gₐ)) * (x.2.1^2)^2| ≤ _
  rw [he]
  exact hb

theorem smooth_on_viable {K : Set Args} {E : ℝ} {d : ℕ}
    (hC : 0 ≤ C) (hK : IsCompact K) (h : K ⊆ viable a C θ E d)
    (D : Finset UnitTorusL2) (hD : ∀ f ∈ D, ‖f‖ ≤ E)
    (hj : terminalFace a ≤ a.grid.k) (hs : -(n/100) ∈ a.grid.arc (terminalFace a)) :
    SmoothSelection hj hs ((n^d)⁻¹) D K n θ (enlarged C) := by
  refine glue hj hs ((n^d)⁻¹) D hK a.pos (enlarged_pos hC).le ?_
  intro z hz
  obtain ⟨i,x,Gₐ,p,hsym,hr,hz',hh⟩ := h hz
  obtain ⟨v,hv,hb,hm,ht⟩ := hh
  rw [hz']
  exact ⟨v,velocity_global (v:=v) hC a.pos p.coupling_bound hm,good_rates (v:=v) p hC hsym hr hv hb hm,
    fun f hf => ht f (hD f hf)⟩

end MovingCap
end Critical.Shield.Prescribed
