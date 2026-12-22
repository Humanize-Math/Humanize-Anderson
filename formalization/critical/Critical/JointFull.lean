import Critical.JointThin
import Critical.AlarmPolar
import Critical.JointDomain

/-! A full-inverse spatial power estimate and a local bound on
the volume of the active set suffice for each compressed test. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

theorem Alarm.Stage.ritz_distance {a : RealAxis.HeatSymbol} {A : Hamiltonian}
    {t δ ε : ℝ} (p : Alarm.Stage a A t δ) (hd : 0 < δ) (he : 0 ≤ ε)
    {S : Set UnitTorus} {f u : UnitTorusL2} (hu : Local.Optimizer a A t S f u)
    (h : Local.Ritz a A t ε S Set.univ f) :
    ‖u-p.R f‖^2 ≤ (δ*ε)*(t/δ)^2 := by
  have ht := p.pos
  have hh := h.compare ht hd he p.lower
  rw [p.all hd,Local.reading,← sub_le_iff_le_add',← sub_div,div_le_iff₀ ht] at hh
  obtain ⟨v,hv,hlim⟩ := hu.approx
  have h₀ : δ/t*‖u-p.R f‖^2 ≤ (⟪f,p.R f⟫_ℂ).re - Local.value a A t S f := by
    refine le_of_tendsto_of_tendsto
      ((((hlim.sub_const (p.R f)).norm).pow 2).const_mul (δ/t))
      (tendsto_const_nhds.sub hv.2) (.of_forall fun l => ?_)
    have hs := p.square f (v l)
    change _ ≤ (⟪f,p.R f⟫_ℂ).re - Local.trial a A t f (v l)
    unfold Local.trial
    linarith only [hs]
  apply le_of_mul_le_mul_left _ (div_pos hd ht)
  exact (h₀.trans hh).trans_eq (by field_simp; ring)

namespace Method
variable {β N n L B τ : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i)) (hn : 0 < n)
  (a : RealAxis.HeatSymbol) (F G : ℕ → C(UnitTorus,ℝ))

def fraction (D E P : ℝ) (k : ℕ) : Prop :=
  let t := r.t (k+1)
  ∀ l < k, D*r.t (l+1) < t → ∀ y, volume.real
    (activeUnion F G l ∩ patch n m.C t y) ≤ E^2/(16*P)*(t/(10*s.δ))^2

def spatial (P : ℝ) (k : ℕ) (A : Hamiltonian) : Prop :=
  let t := r.t (k+1)
  let V := resolved (Local.op a A t)
  ∀ y j, let w := V ((m.probes (Real.sqrt t)).p j y)
    fourth w ≤ P*(t/(10*s.δ))^2

def fullCompression (ε : ℝ) (k : ℕ) (A : Hamiltonian) : Prop :=
  let t := r.t (k+1)
  let w := Real.sqrt t
  ∀ y j, Local.Ritz a A t ε (testing (m.C*n*w) y) Set.univ ((m.probes w).p j y)

theorem sparse_full {k : ℕ} (hk : k < r.k) {P D E ε : ℝ} (hp : 0 < P) (he : 0 < E)
    (h₀ : 0 ≤ ε) (h₁ : 10*s.δ*ε ≤ E/4)
    {A : Hamiltonian} (u : Alarm.Stage a A (r.t (k+1)) (10*s.δ))
    (hf : m.fraction i r (n := n) F G D E P k)
    (hv : m.spatial i r a P k A)
    (hc : m.fullCompression i r (n := n) a ε k A) :
    m.sparseProbes i r hn a F G D E k A := by
  intro y j v h l hl hd
  let t := r.t (k+1)
  let w := Real.sqrt t
  let f := (m.probes w).p j y
  have hu : ∃ T, IsDomainInverse (Local.op a A t) T := ⟨u.R,u.eqn⟩
  have hR : resolved (Local.op a A t) = u.R := by
    rw [resolved,dif_pos hu,hu.choose_spec.unique u.eqn]
  have hh : fourth (u.R f) ≤ P*(t/(10*s.δ))^2 := by
    rw [← hR]
    exact hv y j
  have hi : Integrable (fun x => ‖u.R f x‖^4) (volume : Measure UnitTorus) :=
    (Graph.domain_fourth ⟨u.R f,u.eqn.inDomain _⟩).1
  have hδ := mul_pos (show (0:ℝ) < 10 by norm_num) s.pos
  have h₂ := u.ritz_distance hδ h₀ h (hc y j)
  exact charge_smooth F G l i r hn hk hl hp he h.supported hi hh
    (h₂.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))) (hf l hl hd y)

end Method
end Critical.Shield

