import PaperAlignment.CommonPrescribedStrip

/-! Exact changes in length, the scalar mass, the variance and all ten
kinetic entries on one fixed strip, including its endpoint formulas. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedRayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

def along (x v : State) (u : ℝ) : State :=
  (x.1 + u*v.1, Real.sqrt (x.2.1^2 + u*v.2.1), x.2.2 + u • v.2.2)

theorem along_zero (hg : 0 < x.2.1) (v : State) : along x v 0 = x := by
  simp [along,Real.sqrt_sq hg.le]

theorem along_principal (x v : State) (u : ℝ) : G (along x v u) = G (x + u • v) := rfl

theorem along_continuous (x v : State) : Continuous (along x v) := by
  unfold along
  fun_prop

structure Interior (a : Gauge W φ m B n) (L : ℝ) (x : State) : Prop where
  pos : 0 < L
  coupling : 0 < x.2.1
  strength : x.2.1 * Real.sqrt L ∈ Ioo Real.pi (2*Real.pi)
  mass : |x.1| < 2*Real.exp (2*L)
  principal : ‖kinetic x‖ < 1/16
  clip : a.startTime * (|x.1 - 1| + B * Real.exp (2*L)) < 1/8

namespace Interior
variable (h : Interior a L x) (hₐ : matrixCube Gₐ (1/8)) {j : ℕ}

theorem allowed (h : Interior a L x) : Allowed a L x :=
  ⟨h.pos,⟨⟨h.strength.1.le,h.strength.2.le⟩,h.mass.le,h.principal.le.trans (by norm_num)⟩,
    h.principal.le,h.clip.le⟩

theorem open_ray (h : Interior a L x) (v : State) :
    ∀ᶠ u in 𝓝 (0:ℝ), Interior a (L + u) (along x v u) := by
  have ha := along_continuous x v
  have he := along_zero h.coupling v
  have hl : Continuous (fun t : ℝ => L+t) := by fun_prop
  have hv : Continuous (fun t : ℝ => (along x v t).2.1 * Real.sqrt (L+t)) := by fun_prop
  have hm : Continuous (fun t : ℝ => |(along x v t).1| - 2*Real.exp (2*(L+t))) := by fun_prop
  have hk : Continuous (fun t : ℝ => ‖kinetic (along x v t)‖) := by fun_prop
  have hc : Continuous (fun t : ℝ =>
      a.startTime * (|(along x v t).1 - 1| + B*Real.exp (2*(L+t)))) := by fun_prop
  have hu : ∀ᶠ u in 𝓝 (0:ℝ), 0 < (along x v u).2.1 :=
    ha.snd.fst.continuousAt.eventually (lt_mem_nhds (by simpa only [he] using h.coupling))
  have hs : ∀ᶠ u in 𝓝 (0:ℝ), (along x v u).2.1 * Real.sqrt (L+u) ∈ Ioo Real.pi (2*Real.pi) :=
    hv.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa only [he,add_zero] using h.strength))
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds (by simpa only [add_zero] using h.pos)),hu,hs,
    hm.continuousAt.eventually (gt_mem_nhds (by simpa only [he,add_zero] using sub_neg.mpr h.mass)),
    hk.continuousAt.eventually (gt_mem_nhds (by simpa only [he] using h.principal)),
    hc.continuousAt.eventually (gt_mem_nhds (by simpa only [he,add_zero] using h.clip))]
      with u hl hu hs hm hk hc
  exact ⟨hl,hu,hs,sub_neg.mp hm,hk,hc⟩

open Classical in
def path (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) (u : ℝ) :
    Exposure (Space Ω) hₐ s (10*q.setup.δ) :=
  if k : Allowed a (L+u) (along x v u) then k.view hₐ hj hs else h.allowed.view hₐ hj hs

theorem path_of_allowed (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (u : ℝ)
    (hu : Allowed a (L+u) (along x v u)) :
    h.path hₐ hj hs v u = hu.view hₐ hj hs := by rw [path,dif_pos hu]

theorem path_zero (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) :
    h.path hₐ hj hs v 0 = h.allowed.view hₐ hj hs := by
  have hu : Allowed a (L + 0) (along x v 0) := by
    rw [add_zero,along_zero h.coupling]
    exact h.allowed
  have he (A : ℝ) (y : State) (k : Allowed a A y) (ha : A = L) (hy : y = x) :
      k.view hₐ hj hs = h.allowed.view hₐ hj hs := by
    subst A y
    rfl
  rw [h.path_of_allowed hₐ hj hs 0 hu]
  exact he _ _ hu (add_zero _) (along_zero h.coupling _)

theorem path_symbol (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+u • v)) (1/8),
      (h.path hₐ hj hs v u).bare.ref.D = (matrixKinetic (G (x+u • v)) g).D := by
  filter_upwards [h.open_ray v] with u hu
  rw [h.path_of_allowed hₐ hj hs u hu.allowed,← along_principal]
  exact hu.allowed.symbol hₐ j

#print axioms path_symbol
end Interior
end Critical.Shield.Prescribed
