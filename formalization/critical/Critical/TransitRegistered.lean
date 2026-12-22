import Critical.TransitBackward
import Critical.TransitResetArrive

/-! Keep the actual prefix of a surviving launch as part of validity.
At the original cutoff no observation has been made. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitRegisteredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath

def Present (i : Cutoff) (x : ℝ) (l : ℕ) : Prop :=
  l < i.last → ∃ t : Launch W i b, f i = some t ∧ ∀ hi hk,
    Arrived t (p.run i hi hk).observations A (i.last-l) {x}

def registered (J : ℝ) : Chart :=
  let v := p.installed f A z J
  {v with valid := fun i x l => v.valid i x l ∧ p.Present f A i x l}

theorem registered_last (i : Cutoff) (x : ℝ) :
    (p.registered f A z J).valid i x i.last :=
  ⟨p.installed_valid f A z i x,fun h => (lt_irrefl _ h).elim⟩

variable (rates : Contact.Rates)

def ReturnPass (u J C : ℝ) : Prop :=
  let v := p.registered f A z J
  ∃ K δ c : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < c ∧
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Safe (v.plan i).base → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      v.valid i x l ∧ v.Adjacent i x l K δ c ∧
      v.ReturnLines φ W d B s m i x l C ∧
      RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x l)
        (v.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C v.rate

variable {p f A z rates} {u C : ℝ}

theorem ReturnPass.backward (h : p.ReturnPass f A z rates u J C)
    (hb : 0 < B) (hc : 7 ≤ C)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u) :
    let v := p.registered f A z J
    v.Backward φ W u s.half.half m.half.half
      (v.trackDirections φ W d B s m (v.radialChoice d B s) (v.align φ W d B s m)) B C rates := by
  intro v
  obtain ⟨K,δ,c,hK,hδ,hu,ht,hh⟩ := h
  refine ⟨K,δ,c,hK,hδ,hu,ht,?_⟩
  have he : 0 < v.massRate := z.decay
  obtain ⟨k₁,h₁⟩ := eventually_atTop.mp (reading_budget s.beta hc he)
  filter_upwards [hh,p.installed_uniform f A z hb hm,v.guarded_motion u hK hδ hu ht,
    hp.guard (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop k₁,
    scale_tendsto.eventually (eventually_ge_atTop (8*(2+1+B+1)+2))]
    with j hj hval hguard hbase hk₁ hN
  filter_upwards [hj,hval,hguard,hbase] with i hi hv hg ha
  intro hs a
  let x := (v.plan i).base + i.width*a
  refine ⟨fun _ => p.registered_last f A z i x,?_⟩
  intro l hl hlt ha' hx
  have hn := hN.trans (scale_mono hl)
  apply upper_return rates hb v hlt hn
  intro hgo
  obtain ⟨hcl,had,hline,hr⟩ := hi hs x l hl hlt ha' hx hgo
  have hg' := hg x l hl hlt hx had
  refine ⟨⟨hcl,?_,hr⟩,had⟩
  have hb₀ := ha 0 (by norm_num)
  rw [mul_zero,add_zero] at hb₀
  refine hline.radii ?_ ?_ (h₁ l (hk₁.trans hl)) (by linarith only [hc]) (by linarith only [hb,hn])
  · intro n hn' hn''
    have hjn := hl.trans hn'
    have hni := hn''.trans hlt
    exact v.exact_at φ W d B s m i _ n (hv _ n hjn hni (hb₀ n hjn hni))
  intro n hn' hn''
  apply v.exact_at φ W d B s m
  apply hv x n (hl.trans hn') (hn''.trans hlt)
  rcases Nat.eq_or_lt_of_le hn' with hq | hq
  · subst n
    exact hg'
  rw [show n = l+1 by omega]
  exact hx

end Batch
end Critical.Shield.Method.Vary
