import Critical.TransitFilteredMoment
import Critical.TransitFilteredBasis
import Critical.TransitFilteredTriple

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredScheduleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

theorem assigned_of_pair
    (hc : q.setup.M * (allowance β A*markedAllowance β A v +
      sensorFactor m*markedAllowance β A v*(allowance β A*allowance β A)) ≤ source β A v)
    (ht : BoundaryMarks p r h v V)
    (hf : ∀ l ∈ Finset.Ico (i₀) (j₀), ∀ i, Forward p h l i)
    (hp : ∀ l ∈ Finset.Ico (i₀) (j₀), ∀ i, Paired p r h v V l i) :
    Assigned p r h v V := by
  refine ⟨combinedPrice p r h v V,fun hi z hz => (total_pay p r h v V hi z hz).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun l _ => covered p r h v V l z)),?_⟩
  intro l hl
  choose F hF using fun i => one_pair p r h v V l (Finset.mem_Ico.mp hl).2 i hc
    (ht l hl).1 (hf l hl i) (hp l hl i)
  refine ⟨fun i => source β A v/s.grid.t (l+1)*mass s l i,F,?_,?_,hF⟩
  · intro i
    exact mul_nonneg (div_nonneg (by unfold source; positivity) (s.grid.pos _).le) (mass_nn _ _ _)
  simp only [← Finset.mul_sum,mass,Room.region_price,mul_one,le_refl]

def Schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C c A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {w : Input} {x y : ℝ} (p : s.Shot y) (r : s.Shot x)
    (h : s.Room w) (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator),
    w ∈ Plate β J A → -A/100 ≤ y → y ≤ -β*A → -A/88 ≤ x → x ≤ -A/90 →
    s.BeforeShot w y (2*R) → (∀ᶠ u in 𝓝 w, s.Room u) →
    ∀ {D : ℝ}, D ≤ C*Real.exp (-6*A/25) →
      FilteredCost ((ν₀).restrict (h.safe (s.grid.firstFace x)))
        (warm_pos (h.contact r.bound r.arc).positive)
        (fun z => sandwich (h.contact r.bound r.arc) z v.2.1 (V (s.grid.firstFace x) z))
        (Real.exp (c*A)) (D/(h.contact r.bound r.arc).S^3) →
      BoundaryMarks p r h v V → Assigned p r h v V

theorem schedule {R : ℝ} (hJ : 0 < J) (hR : 0 < R) (C c : ℝ)
    (hp : Padded W φ m B J (2*(2*R))) :
    ∀ᶠ A in atTop, Schedule W φ m B J R C c A := by
  obtain ⟨d,hd,hs⟩ := padded_full hJ (by positivity : 0 < 2*R) hp
  filter_upwards [hs,canPay q.beta hd,enough m,clearance C c,scalar_setup q,
    eventually_ge_atTop (40000:ℝ)] with A he ha hl hc hu hh
  intro s w x y p r h v V hw hy hy' hx hx' h₁ h₂ D hD hF hm
  have hn := hy'.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  refine assigned_of_pair p r h v V (hl v) hm ?_
    (all_paired p r h v V hu.1 hh hx hx' hy hn hc hD hF hm)
  intro l hL
  obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hL
  exact forward_full p h hn (he p h hw hy h₁ h₂) ha l h₄
    (pulse_lower r hx h₃ (h₄.trans_le p.bound))

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
