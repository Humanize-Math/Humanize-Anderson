import Critical.RadialCompareUpdate

/-! A complete stage, including the actual auxiliary field and the
masks, is independent of the final time of the schedule. The heat
symbol is not required to agree with the kinetic operator. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 45000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B L J τ : ℝ} {q : Plan β} {m : Method q.setup}
  {a b : Course (Space Ω) m} {i j : ℕ} {u x y R A : ℝ}


namespace Sync
open VaryMass

variable {s : Setup β} {r : Mesh s N τ} {p : Mesh s M τ}
  {n : ℝ} (hn : 0 < n) (h : RealAxis.HeatSymbol) (d : Sample (Space Ω))

private theorem sample_eq {b c : Sample (Space Ω)} (h : b.ref = c.ref)
    (hv : ∀ z, b.V z = c.V z) : b = c := by
  have he := funext hv
  cases b
  cases c
  simp only at h he
  subst_vars
  rfl

private theorem phase_start (r : Mesh s N τ) (f : Rule (Space Ω)) :
    VaryMass.phase r hn f d 0 = d := rfl

private theorem phase_ref (r : Mesh s N τ) (f : Rule (Space Ω)) (j : ℕ) :
    (VaryMass.phase r hn f d j).ref = d.ref := f.principal r hn d j

private theorem same_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (j : ℕ) (z : Space Ω)
    {b c : Sample (Space Ω)} {t u : ℝ} (ht : 0 < t) (hp : 0 < u) (hh : t = u) (hb : b = c) :
    b.V z + Screen.correction s.M t (heat ht hn)
      (Screen.multiplication (decision W m h j ht n b z)) =
    c.V z + Screen.correction s.M u (heat hp hn)
      (Screen.multiplication (decision W m h j hp n c z)) := by
  subst u c
  rfl

theorem phases (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (he : ∀ k ≤ j, r.t k = p.t k) :
    VaryMass.phase r hn (m.rule W r h n) d j = VaryMass.phase p hn (m.rule W p h n) d j := by
  induction j with
  | zero =>
    exact (phase_start hn d r (m.rule W r h n)).trans (phase_start hn d p (m.rule W p h n)).symm
  | succ j ih =>
    have hc := ih (fun k hk => he k (Nat.le_succ_of_le hk))
    exact sample_eq ((phase_ref hn d r (m.rule W r h n) (j+1)).trans
      (phase_ref hn d p (m.rule W p h n) (j+1)).symm)
      (fun z => (update hn h d W m r j z).trans
        ((same_step hn h W m j z (r.pos (j+1)) (p.pos (j+1)) (he _ le_rfl) hc).trans
          (update hn h d W m p j z).symm))

private theorem same_raw_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (j : ℕ) (z : Space Ω)
    {b c : Sample (Space Ω)} {t u : ℝ} (ht : 0 < t) (hp : 0 < u) (hh : t = u) (hb : b = c) :
    b.V z + Screen.correction s.M t (heat ht hn)
      (Screen.multiplication (rawDecision W m h j ht n b z)) =
    c.V z + Screen.correction s.M u (heat hp hn)
      (Screen.multiplication (rawDecision W m h j hp n c z)) := by
  subst u c
  rfl

theorem rawPhases (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (he : ∀ k ≤ j, r.t k = p.t k) :
    VaryMass.phase r hn (m.rawRule W r h n) d j = VaryMass.phase p hn (m.rawRule W p h n) d j := by
  induction j with
  | zero =>
    exact (phase_start hn d r (m.rawRule W r h n)).trans (phase_start hn d p (m.rawRule W p h n)).symm
  | succ j ih =>
    have hc := ih (fun k hk => he k (Nat.le_succ_of_le hk))
    exact sample_eq ((phase_ref hn d r (m.rawRule W r h n) (j+1)).trans
      (phase_ref hn d p (m.rawRule W p h n) (j+1)).symm)
      (fun z => (rawUpdate hn h d W m r j z).trans
        ((same_raw_step hn h W m j z (r.pos (j+1)) (p.pos (j+1)) (he _ le_rfl) hc).trans
          (rawUpdate hn h d W m p j z).symm))

end Sync

end Critical.Shield.Method.MeanPath
