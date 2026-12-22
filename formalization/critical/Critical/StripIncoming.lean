import Critical.StripFace
import Critical.RollingMargin

/-! Away from the incoming face of an integer strip, the extension
and the physical schedule agree on the entire observed prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

variable {a₀ a₁ : ℝ} {f : ℝ → State}

def Incoming (g : Gauge W φ m B (-a₁)) (v : Gauge W φ m B M) (z : State)
    (y R : ℝ) : Prop :=
  ⌊M⌋₊ ≠ ⌊-a₁⌋₊ →
    Margin (v.sample z) P y R → Through (g.rolling M z) P y (19/20*R)

theorem spare_margin (h : Margin a P y R) (hr : 0 < R) : Through a P y (19/20*R) := by
  intro i hi x hx hxy
  exact (h i hi x hx hxy).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) a.i.variance_pos.le)

theorem Tube.resume (h : Tube W φ m B J R N) (d : ArcData W φ m B (2*J) R y a₀ a₁ f)
    (hn : N ≤ -t) (ht : t ∈ Icc a₀ a₁)
    (g : Gauge W φ m B (-a₁)) (v : Gauge W φ m B (-t))
    (hv : CheckAt v (f t) J R y i)
    (hs : Trajectory.Body.Strict β (-t) (f t)) (hr : Margin (v.sample (f t)) P y R)
    (hi : t = a₀ → Incoming g v (f t) y R) :
    ∀ᶠ u in 𝓝[Icc a₀ a₁] t, Zone W φ m B (2*J) R y (-u) (f u) := by
  rcases (ht.1.trans ht.2).eq_or_lt with hsame|hspan
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hh : u = t := le_antisymm ((hu.2.trans_eq hsame.symm).trans ht.1)
      ((ht.2.trans_eq hsame.symm).trans hu.1)
    subst u
    exact hv.zone
  refine d.advance ht hv.zone ?_ g ?_
  swap
  · have hh : y ≤ -β*(-t) := d.length.trans (mul_le_mul_of_nonpos_left
      (neg_le_neg ht.1) (neg_nonpos.mpr q.beta.le))
    rcases ht.1.eq_or_lt with hleft|hleft
    · by_cases he : ⌊-t⌋₊ = ⌊-a₁⌋₊
      · exact spare_margin (g.to_rolling v _ (neg_lt_neg (hleft.symm.trans_lt hspan)) he hh hr) h.radius
      exact hi hleft.symm he hr
    refine spare_margin ?_ h.radius
    exact (g.through_margin v _ (neg_le_neg ht.2) (d.floor_eq ⟨hleft,ht.2⟩)
      (d.length.trans_lt (mul_lt_mul_of_neg_left (neg_lt_neg hleft)
        (neg_neg_of_pos q.beta)))).mpr hr
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact local_loose (d.cont _ ht) v.large h.mass (h.wide.trans_le hn) hv.valid hs
    (h.strength _ hn v hv.valid)

end Critical.Shield.Method.Vary
