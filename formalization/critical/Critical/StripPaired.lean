import Critical.StripFinite
import Critical.StripStage

/-! Local two-loop inputs imply the strict clock and matrix
inequalities on the entire admissible prefix. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body
open scoped FixedMass Topology
set_option maxHeartbeats 320000
variable {x : Body} {L M N D δ u y β J K t : ℝ} {e f : Endpoint}
    {p : StripChain Body (-L) (-N)} {j : ℕ} {U : ℕ → ℝ → Prop} {r : Rules}

namespace Rules

def allowance (r : Rules) := 12*(1+4*r.K^2)

def accumulated (r : Rules) := Body.loss r.allowance

theorem basic (r : Rules) : 1 ≤ r.K ∧ r.K ≤ r.allowance ∧ 128 ≤ r.allowance := by
  have hh := r.size
  unfold allowance
  constructor
  · linarith
  constructor <;> nlinarith only [hh,sq_nonneg (r.K-1)]

theorem positive (r : Rules) : 0 < r.accumulated :=
  lt_of_lt_of_le (zero_lt_one.trans_le (r.basic.1.trans r.basic.2.1))
    (loss_ge (r.basic.1.trans r.basic.2.1))

def Calibrated (r : Rules) (N : ℝ) :=
  RangeOK r.K r.allowance N r.δ ∧ SwitchOK r.K N r.δ r.c

theorem calibrate (r : Rules) (hu : r.δ < 1/4) : ∀ᶠ N in atTop, r.Calibrated N :=
  (RangeOK.eventually r.basic.1 r.basic.2.1 r.power hu).and
    (SwitchOK.eventually r.basic.1 r.power hu r.rate)

end Rules
namespace StripChain

def Paired (p : StripChain Body (-L) (-N)) (r : Rules) (x : Body)
    (U : ℕ → ℝ → Prop) (j : ℕ) (t : ℝ) : Prop :=
  ∃ e f : Endpoint,
    AtPoint e L x ∧ AtPoint f (-t) (p.piece x j t) ∧
    Measured e r.K N r.δ ∧ Measured f r.K N r.δ ∧
    e.run.time e.run.n = f.run.time f.run.n ∧
    FiniteTest (G x) (G (p.piece x j t)) e f r.K ∧
    p.Observe x U r.K N r.δ r.c j t (e.run.value e.run.n) (f.run.value f.run.n)

theorem sizes (hj : j < p.n) (ht : t ∈ p.arc j) : N ≤ -t ∧ -t ≤ L := by
  have hh := ht.2.trans ((p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop)
  have he := p.start.ge.trans ((p.order (Nat.zero_le _)).trans ht.1)
  constructor <;> linarith only [hh,he]

theorem Paired.balance (h : p.Paired r x U j t) (hf : r.Follows p)
    (hc : r.Calibrated N) (hd : r.δ < 1/4)
    (hl : (4/3)*N ≤ L) (hl' : L ≤ 2*N)
    (hx : Safe β J L x) (hz : Safe β J (-t) (p.piece x j t)) (hb : β ≤ 1)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : p.Until U j t)
    (ha : Balanced u r.accumulated r.δ L L x) :
    Balanced u r.accumulated r.δ N (-t) (p.piece x j t) := by
  obtain ⟨e,f,he,hf',h₁,h₂,ht',hpart,ho⟩ := h
  obtain ⟨hk,hd₁,hd₂⟩ := r.basic
  have hn := zero_lt_one.trans_le hc.1.large
  obtain ⟨hm,hM⟩ := sizes hj ht
  obtain ⟨hy,hg⟩ := ho.measure (hf.2.1 x) hj ht hu hc.2 hk
    (le_refl r.allowance) hc.1.large r.power
  have he := compare_clock hx hz hb (hm.trans hM) (by linarith only [hl',hn])
    hm (by linarith only [hM,hl',hn]) he hf' h₁ h₂ ht' hpart hk hd₁ hd₂ hc.1 hd hg hy
  exact ha.move r.positive r.power hn hl (hg.trans
    (div_le_div_of_nonneg_right (loss_ge (hk.trans hd₁)) hn.le)) he

end StripChain
end Critical.Trajectory
