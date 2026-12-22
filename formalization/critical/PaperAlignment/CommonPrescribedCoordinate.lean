import PaperAlignment.CommonPrescribedSite

/-! The ten centered coordinates are exact for every symmetric bare
matrix, and the total strip record recovers the original data. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedCoordinateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

def center (i : Cutoff) (c : ℝ) (M : KineticMatrix) : State :=
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  (c, coupling i.strength i.ε, fun k =>
    let p := (e.symm k).val
    M p.1 p.2 - (1:KineticMatrix) p.1 p.2)

variable {i : Cutoff} {M : KineticMatrix} {c : ℝ}

theorem center_matrix (h : ∀ a b, M a b = M b a) : G (center i c M) = M := by
  ext l k
  have he (l k : Fin 4) (hle : l ≤ k) : G (center i c M) l k = M l k := by
    let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
    let p : Record.Upper := ⟨(min l k,max l k),min_le_max⟩
    have hv : (e.symm (Trajectory.Body.index l k)).val = (l,k) := by
      change (e.symm (e p)).val = _
      rw [e.symm_apply_apply]
      exact Prod.ext (min_eq_left hle) (max_eq_right hle)
    let v := (e.symm (Trajectory.Body.index l k)).val
    change (1:KineticMatrix) l k + (M v.1 v.2 - (1:KineticMatrix) v.1 v.2) = _
    rw [show v = (l,k) from hv]
    dsimp only
    ring
  rcases le_total l k with hl|hl
  · exact he l k hl
  exact (Trajectory.Body.symm _ l k).trans ((he _ _ hl).trans (h k l))

theorem center_data (p : AnchorSite a i (center i c M) Gₐ)
    (h : ∀ a b, M a b = M b a) :
    let r := p.interior.allowed.data
    r.i = i ∧ r.c = c ∧ r.G = M := by
  intro r
  let d := p.interior.allowed
  have hv := values d.pos _ d.inside
  refine ⟨?_, hv.1,hv.2.2.trans (center_matrix h)⟩
  have hs : r.i.strength = i.strength := by
    change (record d.pos _).i.strength = _
    rw [exact_record d.pos _ d.inside]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr i.length_pos).ne'
  have he : r.i.ε = i.ε := by
    change (record d.pos _).i.ε = _
    rw [record_scale,Cutoff.length,logCutoff,Real.exp_neg,Real.exp_log (one_div_pos.mpr i.positive),one_div,inv_inv]
  cases hr : r.i
  rw [hr] at hs he
  cases i
  simp only [Cutoff.mk.injEq]
  exact ⟨he,hs⟩

#print axioms center_data
end Critical.Shield.Prescribed
