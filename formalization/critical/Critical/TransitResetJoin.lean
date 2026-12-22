import Critical.TransitResetLaw
import Critical.TransitResetKeep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetJoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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

open MeanPath


/-- Interior vertices use one descent strip. The terminal vertex is
the original law, so that one also crosses the first, non-dyadic strip.
The count of arcs on this extra strip is bounded using its own length. -/
theorem law_resets {C σ : ℝ} (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hx : Inside i.length (Trajectory.Body.entry i x))
    (hs : p.Cleared z J i x j) (hv : j+1 < i.last → p.Cleared z J i x (j+1))
    (hsites : let g := p.run i hi (hj.trans_lt hl)
              ∀ n, n ≤ i.last-j → ∀ hn, OnSites W φ m B J b.B (g.chain n hn) (g.body n x))
    (hz : 1 ≤ scale j) (hc : 0 ≤ C)
    (h : ∀ N ∈ Icc (scale j) (2*scale j), LawRays W φ m B J b.B N (scale j) C σ r) :
    let v := p.installed f A z J
    RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x j)
      (v.vertex φ (Seed.copy W 0) i x (j+1)) (scale j) (C+33*r.K) σ := by
  intro v
  have hp := scale_pos j
  have hk := hj.trans_lt hl
  have hK : 0 ≤ r.K := by linarith only [r.size]
  have hC : C ≤ C + 33*r.K := by linarith only [hK]
  have he := dyadic_index hl
  have hn : i.last-j < i.last+1-k := by omega
  have hf := p.follows i hi hk
  obtain ⟨c,hc',hsteps⟩ := Descent.law_step hi hf hn
    (hsites _ le_rfl hn) (h _ (by rw [he]; exact ⟨le_rfl,by linarith only [hp]⟩)) hz hc
  rw [he] at hc'
  rw [p.installed_law f A z hi hj hl hs]
  rcases Nat.eq_or_lt_of_le hl with hlast|hinner
  · have hhi : i.stopLength 1 ≤ 2*scale j := by
      have hh := (gate_clock hi).2.2
      rwa [← hlast,scale_succ,mul_comm (scale j)] at hh
    have hn' : 0 < i.last+1-k := by omega
    obtain ⟨c₀,hc₀,hr⟩ := Descent.law_step hi hf hn'
      (hsites _ (Nat.zero_le _) hn') (h _ ⟨i.stop_lower hi hl (by omega),hhi⟩) hz hc
    rw [show i.last-j = 1 by omega] at hsteps ⊢
    rw [Chart.vertex,if_neg (not_lt.mpr hlast.ge),← state_law_entry W φ hx]
    apply ((hsteps.append hr).charge hC).close
    have hpos : 0 ≤ i.stopLength 1 := hp.le.trans (i.stop_lower hi hl (by omega))
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hhi 5) hK
    rw [Nat.cast_add]
    change (c₀:ℝ) ≤ r.K*i.stopLength 1 ^ 5 at hc₀
    linarith only [hc',hc₀,hpow,mul_nonneg hc (pow_nonneg hp.le 5)]
  rw [p.installed_law f A z hi (by omega) hinner (hv hinner),
    show i.last-(j+1)+1=i.last-j by omega]
  exact (hsteps.charge hC).close (hc'.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc,hK]) (pow_nonneg hp.le 5)))

end Batch
end Critical.Shield.Method.Vary

