import Critical.TransitGateTip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateFinishInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {ζ T : ℝ}

/-- The post-insertion face is tested separately, using the bound
for the physical jump on the last layer. -/
def GateFace (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B T : ℝ)
    (a : Course (Space Ω) m) : Prop :=
  BeforeCap P T a → a.Origin W φ (2+1) B ∧ priorSafe a P a.r.k ∧
    ∀ j < a.r.k, let X := a.r.logPoint (j+1)
      |heightAt a P (j+1) X - heightAt a P j X| ≤ (a.i.length⁻¹)^3

private theorem close_face (hR : 80 ≤ R) (hL : 1 ≤ a.i.length)
    (hc : |2*Real.pi^2/a.i.variance-a.i.length| ≤ a.i.length/8)
    (hk : 0 < a.r.k)
    (h : ∀ j < a.r.k, ∀ t ∈ a.r.arc j, |heightAt a P j t| ≤ (29/20*R)*a.i.variance)
    (hp : ∀ j < a.r.k, let X := a.r.logPoint (j+1)
      |heightAt a P (j+1) X - heightAt a P j X| ≤ (a.i.length⁻¹)^3) :
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, |heightAt a P j t| ≤ (3/2*R)*a.i.variance := by
  intro j hj t ht
  rcases hj.eq_or_lt with he|hl
  · subst j
    rw [a.r.last_arc,Set.mem_singleton_iff] at ht
    subst t
    have hv : a.i.length⁻¹ ≤ a.i.variance := by
      rw [← one_div]
      exact StripChain.endpoint_lower a.i.length_pos (by linarith only [hc,hL])
    have hd : (a.i.length⁻¹)^3 ≤ a.i.variance :=
      (pow_le_of_le_one (inv_nonneg.mpr a.i.length_pos.le) (inv_le_one_of_one_le₀ hL)
        (by decide : (3:ℕ) ≠ 0)).trans hv
    let j := a.r.k-1
    have hj : j < a.r.k := Nat.sub_lt hk Nat.one_pos
    have h₀ := h _ hj _ (a.r.arc_right j)
    have h₁ := hp _ hj
    dsimp only at h₁
    rw [show j+1 = a.r.k from Nat.sub_add_cancel hk] at h₀ h₁
    linarith only [h₀,h₁,hd,mul_le_mul_of_nonneg_right hR a.i.variance_pos.le,
      a.i.variance_pos,abs_sub_abs_le_abs_sub (heightAt a P a.r.k (a.r.logPoint a.r.k))
        (heightAt a P j (a.r.logPoint a.r.k))]
  exact (h _ hl _ ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hR]) a.i.variance_pos.le)

theorem GateTip.finish (u : GateTip W φ m B J R N L x ζ) (h : GateWindow W φ m B J R N)
    (hL : 1 ≤ L) (hl : N ≤ L) (hT : 4*(3/2*R) < T)
    (g : Gauge W φ m.half B L) (hc : GateMate a (g.sample x))
    (ht : a.r.logPoint a.r.k ≤ -β*N) (hd : GateFace W φ m B T a) :
    (∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, |heightAt a P j t| ≤ (3/2*R)*a.i.variance) ∧
    (GateLinks W φ m B L → a.r.logPoint a.r.k = -β*N → |ζ-m.terminalRead P a| ≤ 1/4) := by
  have hh := hc.bounds ht (u.small g)
  obtain ⟨ho,hs,hj⟩ := hd fun j hj _ t hm => (hh _ hj _ hm).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hT,h.radius]) a.i.variance_pos)
  have he : a.i.length = L := (congrArg Cutoff.length hc.cutoff).trans (g.at_length x)
  refine ⟨close_face h.radius (he.symm ▸ hL) ?_ (Half.steps ho) hh hj,fun h' ht' => u.link h' g hc ho ht' hs⟩
  rw [he,hc.cutoff]
  exact h.clock hl u.safe g

end Critical.Shield.Method.Vary
