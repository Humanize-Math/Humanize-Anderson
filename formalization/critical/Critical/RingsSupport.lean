import Critical.RingsInsert

/-! A localization error depends only on the solution out to the
cutoff radius plus the range of the inserted potential. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsSupportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

namespace Gate
variable (d : Gate z s B) (u : UnitTorusDomain)

theorem twice (e : Gate z r B) (h : 128*s ≤ r) :
    d.p.cut (e.p.cut u) = d.p.cut u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [d.p.ae (e.p.cut u),e.p.ae u,d.p.ae u] with x hx hy hz
  rw [hx,hy,hz]
  rcases le_or_gt (dist x z) r with hh|hh
  · rw [(e.inside x hh).1,Complex.ofReal_one,one_mul]
  rw [(d.outside x (h.trans_lt hh)).1,Complex.ofReal_zero,zero_mul,zero_mul]

theorem supported (ht : 0 < t) (e : Gate z r B) (h : 128*s+Real.sqrt t ≤ r)
    (hi : Insert V M t n) :
    defect (embed V) d.p.cut u = defect (embed V) d.p.cut (e.p.cut u) := by
  have hw := Real.sqrt_pos.mpr ht
  let w := Real.sqrt t
  have he : Decay.Separate (fun x => dist x z/w) w (128*s/w) (r/w)
      (d.p.cut (d.p.cut u)) (u-e.p.cut u) := by
    refine ⟨hw,?_,?_,?_,?_⟩
    · intro x y
      rw [← sub_div,abs_div,abs_of_pos hw,one_div,mul_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le x y z) hw.le
    · rw [show 128*s/w+1 = (128*s+w)/w by field_simp [show 0 < w from hw]]
      exact div_le_div_of_nonneg_right h hw.le
    · exact d.p.low (fun x hx => (d.outside x ((div_lt_div_iff_of_pos_right hw).mp hx)).1) _
    exact e.p.high_diff (fun x hx => (e.inside x ((div_lt_div_iff_of_pos_right hw).mp hx).le).1) _
  have hh := hi.vanish he
  rw [hi.symm,Submodule.coe_sub,map_sub,inner_sub_right,sub_eq_zero] at hh
  have hd := congrArg (starRingEnd ℂ) hh
  simp only [inner_conj_symm] at hd
  rw [defect,defect,d.twice u e (by linarith only [h,hw])]
  congr 2


theorem localized (hs : 0 < s) (hM : 0 ≤ M) (ht : 0 < t) (hn : 0 < n)
    (hi : Insert V M t n) (e : Gate z (256*max s (Real.sqrt t)) B) :
    s^2*defect (embed V) d.p.cut u ≤
      min (fee B M/n^2) (2*M*s^2/t)*mass z (32768*max s (Real.sqrt t)) u := by
  have wh := d.supported u ht e (by
    linarith only [le_max_left s (Real.sqrt t),le_max_right s (Real.sqrt t),hs]) hi
  rw [wh,show 32768*max s (Real.sqrt t) = 128*(256*max s (Real.sqrt t)) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.upper u)
    (le_min (div_nonneg (fee_nn _ hM) (sq_nonneg _)) (by positivity)))
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min (d.insert_cost _ hs hM ht hn hi) ?_
  refine (mul_le_mul_of_nonneg_left (d.crude (e.p.cut u) V) (sq_nonneg _)).trans ?_
  rw [← mul_assoc,show 2*M*s^2/t = s^2*(2*(M/t)) by ring]
  gcongr; exact hi.size

end Gate
end Critical.Shield.Rings
