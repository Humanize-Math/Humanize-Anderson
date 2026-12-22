import Critical.TransitSeedPrefix
import Critical.RecordBand
import Critical.Budget

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedChargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Critical.Budget
namespace View
variable {β N Z : ℝ} (q : Plan β)


/-- Use one damping and one heat radius on the whole comparison
interval, even when its top edge consists of two shooting strips. -/
def rate (N Z : ℝ) := tau a*Z/N
def cap := traceCap q (2*β)
def D := max (4+3*cap q*Real.exp 2+cap q) (3*cap q+2*Wegner.constant*cap q)

theorem large : 160000 ≤ cap q := le_max_left _ _

theorem one : 1 ≤ D q := by
  refine le_trans ?_ (le_max_left _ _)
  have hc := large q
  have hp := Real.exp_pos 2
  nlinarith only [hc,hp]

theorem amount_mono (l : Loss) {u F σ σ' : ℝ} (hN : 4 ≤ N)
    (hc : 0 ≤ F) (hs : 0 < σ) (he : σ ≤ σ') :
    l.amount σ' u N F ≤ l.amount σ u N F := by
  have hp : 0 < N := by linarith only [hN]
  have hk := l.pos
  have h₀ : 0 ≤ l.relative u N := by unfold Loss.relative Loss.factor; positivity
  have hu := pow_le_pow_left₀ (inv_nonneg.mpr (hs.le.trans he)) (one_div_le_one_div_of_le hs he
    |> fun e => by simpa only [one_div] using e) 2
  unfold Loss.amount Loss.dampCost
  gcongr

structure Charges (N Z : ℝ) : Prop where
  low : Z ≤ N
  upper : N ≤ 4*Z
  pos : 0 < Z
  tiny : β ≤ 1/100000000
  ready : q.setup.loss.Ready (2*β) N
  log : Real.log 10 ≤ 4*(rate N Z*N)
  small : q.setup.loss.amount (Real.exp (-5*(rate N Z*N))) (a/4) N
      (cap q * Real.exp (4*(2*β)*N)) ≤
    D q * Real.exp (-7*(rate N Z*N)/2)

theorem rate_eq (h : 0 < N) : rate N Z*N = tau a*Z :=
  div_mul_cancel₀ _ h.ne'

theorem charges (hb : β ≤ 1/100000000) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (4*Z), Charges q N Z := by
  have he : 2*(5*tau a)+4*(2*β)+7*tau a/2 < (a/4)/10 := by
    unfold tau a; linarith only [hb]
  have ht := q.setup.loss.eventual_amount (C := cap q) he
    (by norm_num [tau,a])
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.and (q.setup.loss.ready (by
    linarith only [q.beta] : 0 < 2*β)))
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (Real.log 10 / (4*tau a))] with Z hT' hz hlog
  rintro N ⟨hl,hu⟩
  have hn := hz.trans_le hl
  obtain ⟨ha,hr⟩ := hT N (hT'.trans hl)
  refine ⟨hl,hu,hz,hb,hr,?_,?_⟩
  · rw [rate_eq hn]
    rw [div_le_iff₀ (by norm_num [tau,a] : 0 < 4*tau a)] at hlog
    linarith only [hlog]
  rw [rate_eq hn]
  have hc : 0 ≤ cap q := by linarith only [large q]
  have hs : Real.exp (-(5*tau a)*N) ≤ Real.exp (-5*(tau a*Z)) := by
    apply Real.exp_le_exp.mpr
    unfold tau a
    linarith only [hl]
  refine (amount_mono _ hr.2.1 (mul_nonneg hc (Real.exp_pos _).le)
    (Real.exp_pos _) hs).trans (ha.trans ?_)
  refine (Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le (one q))
  unfold tau a
  linarith only [hl]

namespace Charges
variable {q} (h : Charges q N Z)
include h

theorem positive : 0 < N := h.pos.trans_le h.low
theorem rate_pos : 0 < rate N Z := by
  have := h.positive
  have := h.pos
  unfold rate tau a; positivity

theorem rate_bound : rate N Z ≤ tau a := by
  unfold rate
  rw [div_le_iff₀ h.positive]
  exact mul_le_mul_of_nonneg_left h.low (by norm_num [tau,a])

theorem room : 5*(2*β)+rate N Z/2 ≤ rate N Z := by
  have he : tau a/4 ≤ rate N Z := by
    unfold rate
    rw [le_div_iff₀ h.positive]
    unfold tau a
    linarith only [h.upper]
  unfold tau a at he
  linarith only [he,h.tiny]

theorem damp : Real.exp (-5*(rate N Z*N)) ≤ 1 ∧
    (Real.exp (-5*(rate N Z*N)))⁻¹^2 ≤ Real.exp (4*N) := by
  rw [rate_eq h.positive,← Real.exp_neg,sq,← Real.exp_add,Real.exp_le_one_iff,Real.exp_le_exp]
  unfold tau a
  constructor <;> linarith only [h.pos,h.low]

end Charges
end View
end Critical.Seed
