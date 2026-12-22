import Critical.ResidualSites
import Critical.ResidualDecay
import Critical.ContactClusterGroups

/-! Local replacements on the restored tape. Only one compact
neighborhood is used for both ends of a short matrix entry. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsApartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsApartTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R : ℝ} {a₀ b₀ : UnitTorus} {T₀ : Ω → Tape j}

def patched (T : Ω → Tape j) (x : UnitTorus) (R : ℝ) (F : Tape j → ℂ) (z : Ω) :=
  F (splice x (12*R) R (T z))

def SeparateTape (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (d : ℝ) : Prop :=
  ∀ {R : ℝ} {x y : UnitTorus}, 0 < R → d ≤ R → 32*R ≤ dist x y →
  ∀ {F G : Tape j → ℂ}, Measurable F → Measurable G →
  IndepFun (patched T x R F) (patched T y R G) (P : Measure Ω)

structure Probe (w : ℝ) (x : UnitTorus) (f : H) : Prop where
  inside : Inside f x w
  size : ‖f‖ ≤ 16*w^2

theorem site_probe (hw : 0 < w) (b : Seed.Cover w) (l : Fin b.n) :
    Probe w (b.center l) (slice b l unitVector) :=
  ⟨slice_inside b l _,slice_unit b l hw⟩

def toll (w E κ R : ℝ) := w^2*E*Real.exp (-(κ*(R/w)))

structure Local (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (X : H → H → Ω → ℂ) (w E D κ : ℝ) : Prop where
  far : ∀ {x y f g R}, Probe w x f → Probe w y g → D*w ≤ R → R ≤ dist x y →
    RMS P (X f g) (toll w E κ R)
  short : ∀ {x y f g R}, Probe w x f → Probe w y g → D*w ≤ R → dist x y ≤ R →
    ∃ F : Tape j → ℂ, Measurable F ∧ RMS P (fun z => X f g z-patched T x R F z) (toll w E κ R)

variable {φ W i y} {V J : ℝ}

theorem Controlled.separated (h : Controlled φ W i y γ c A V J) (hw : 0 < w)
    (ht : y.S=w^2) (hu : w ≤ 1) (hd : 0 < D) (he : 0 ≤ E) (hk : 0 < κ)
    (hs : SeparateTape P T₀ (D*w))
    (hl : Local P T₀ (value φ W i y γ c) w E D κ) (b : Seed.Cover w) :
    Separated P b (sites φ W i y γ c b) (coefficient V J δ*A^2) E D κ := by
  refine ⟨hw,hu,mul_nonneg (zero_le_one.trans (coefficient_one h.cost h.nn y.pos)) (sq_nonneg _),
    he,hk,hd,h.site hw ht b,fun l k _ hr hh =>
      hl.far (site_probe hw b l) (site_probe hw b k) hr hh,?_⟩
  intro l k a e R hr hv hv' hh
  obtain ⟨F,hF,hf⟩ := hl.short (site_probe hw b l) (site_probe hw b k) hr hv
  obtain ⟨G,hG,hg⟩ := hl.short (site_probe hw b a) (site_probe hw b e) hr hv'
  exact ⟨_,_,hs ((mul_pos hd hw).trans_le hr) hr hh hF hG,hf,hg⟩

end Residual

end Critical.Trajectory.FirstContact.Outer
