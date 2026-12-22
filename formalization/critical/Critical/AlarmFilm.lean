import Critical.AlarmMixTape
import Critical.AlarmThin
import Critical.AlarmSlot

/-! Localized polarized readings in the actual tape law. Shorten the
replay at radius w/n. Outside the union of earlier alarms, the readings
on this tape agree with the readings of the original screened form. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {w C κ γ t K : ℝ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

def tapeRange (K : ℝ) := 2*(48+m.dependency+K)+1

theorem physical_proxies (k : Kernel (supply P) V ht)
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ i.length) (hj : j < r.k) (hw : 0 < w)
    (hu : w ≤ 1) (htime : r.t j ≤ w^2) (hk : 0 < κ)
    (hk' : 0 ≤ K) (hpad : m.padding φ i r j ≤ K*w)
    (hcost : (r.k:ℝ)*((2*(48*n^2+3)+1)^4*Real.exp (-(β/2)*i.length)) ≤
      Real.exp (-(β/4)*i.length))
    (ha : ∀ l < j, ∀ b, (supply P).real (m.active W φ i r B c d a hn l b) ≤
      Real.exp (-(β/2)*i.length))
    (p : Space Ω → Medium a d (w^2) (10*s.δ))
    (hU : ∀ z, (p z).U = (m.live W φ i r B c d a hn j).start.V z)
    (hV : ∀ z, V z = (p z).effective)
    (hp : ∀ z, (p z).Localize κ)
    (h : Sources a d w ht C γ) :
    Proxies (supply P) V ht w
      ((3+Real.exp (decayRate β γ κ))*entryCost (10*s.δ) C κ) (tapeRange m K)
      (decayRate β γ κ) := by
  let δ := 10*s.δ
  let D := entryCost δ C κ
  let g := decayRate β γ κ
  have hd : 0 < δ := mul_pos (by norm_num) s.pos
  have he : C^2/δ+C^2 ≤ D := le_max_left _ _
  have hg : 0 < g := decayRate_pos s.beta h.rate hk
  have hD : 0 ≤ D := le_trans (by positivity) he
  suffices hh : RegionalSlots W φ i m r j V ht w D (tapeRange m K) g by
    refine hh.proxies k hj hD hg (fun x y => .of_forall fun z => ?_)
    rw [slot,hV,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hw.le]
    exact (h.range hw hd (p z)).trans he
  intro R hR
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨l,hl,hdep,hshort⟩ := shorten_scaled m r hn hw hj htime hR
  let active (k) := m.active W φ i r B c d a hn k
  let T := 48*(R*w)
  let A := m.startAt i r B c d a hn j l
  let data := m.data W φ i r j
  refine ⟨T+m.cost r n l,?_,?_⟩
  · have hh : m.padding φ i r j ≤ K*(R*w) :=
      hpad.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hR) hk')
    unfold T tapeRange
    linarith only [hdep,hh,mul_pos hR₀ hw]
  intro x y
  let F (u) := response a d w δ ht x y R (A.A u)
  let E := spill r active l j x w R
  refine ⟨F,E,response.measurable A,fun _ => (h.amplitude hw hd).trans he,?_,?_,?_,?_⟩
  · intro hfar
    exact funext fun _ => response.zero hfar
  · intro u v huv
    apply response.congr
    intro f hf
    have hh := agreement i m r B c d a hn j (x := x) (R := T) (u := u) (v := v)
      hn₁ l huv f hf
    change A.V u f = A.V v f at hh
    rw [Screen.form,Screen.form,Sample.apply,Sample.apply,hh]
  · refine (spill_rare active x hj hn hR hshort hn₂ ha hcost).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (show g ≤ β/8 from min_le_left _ _) hR₀.le))) 2))
  filter_upwards [k.real] with z hz hz'
  have heq : A.A (data z) = (m.prior W r a hn (original W φ i B c d) l).A z :=
    m.same_start W φ i r B c d a hn j l hl z
  have hh : AgreeOn (d.D + (p z).U.toLinearMap.comp UnitTorusDomain.subtype)
      (A.A (data z)) x T := by
    have hr : (m.live W φ i r B c d a hn j).start.ref = d :=
      (m.rule W r a n).principal r hn (original W φ i B c d) j
    have ht' : d.D + (p z).U.toLinearMap.comp UnitTorusDomain.subtype =
        (m.live W φ i r B c d a hn j).start.A z := by
      rw [Sample.A,hr,hU]
    rw [ht',heq]
    exact quiet ((m.rule W r a n).paint r hn (original W φ i B c d))
      (original W φ i B c d) hn hl x hz'
  rw [slot,hV]
  rw [hV] at hz
  exact h.approx hw hu hd hk (p z) (hp z) hR₀ (hz (x,y)) hh

end Critical.Shield.Alarm

