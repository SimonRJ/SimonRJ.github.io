import Wire14_00
import Wire14_01
import Wire14_02
import Wire14_03
import Wire14_04
import Wire14_05
import Wire14_06
import Wire14_07
import Wire14_08
import Wire14_09
import Wire14_10
import Wire14_11
import Wire14_12
import Wire14_13
import Wire14_14
import Wire14_15
import Wire14_16
import Wire14_17
import Wire14_18
import Wire14_19
import Wire14_20
import Wire14_21
import Wire14_22
import Wire14_23
import Wire14_24
import Wire14_25
import Wire14_26
import Wire14_27
import Wire14_28
import Wire14_29
import Wire14_30
import Wire14_31
import Wire14_32
import Wire14_33
import Wire14_34
import Wire14_35
import Wire14_36
import Wire14_37
import Wire14_38
import Wire14_39
import Wire14_40
import Wire14_41
import Wire14_42
import Wire14_43
import Wire14_44
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rows14 : List Row := [row14_0,row14_1,row14_2,row14_3,row14_4,row14_5,row14_6,row14_7,row14_8,row14_9,row14_10,row14_11,row14_12,row14_13,row14_14,row14_15,row14_16,row14_17,row14_18,row14_19,row14_20,row14_21,row14_22,row14_23,row14_24,row14_25,row14_26,row14_27,row14_28,row14_29,row14_30,row14_31,row14_32,row14_33,row14_34,row14_35,row14_36,row14_37,row14_38,row14_39,row14_40,row14_41,row14_42,row14_43,row14_44,row14_45,row14_46,row14_47,row14_48,row14_49,row14_50,row14_51,row14_52,row14_53,row14_54,row14_55,row14_56,row14_57,row14_58,row14_59,row14_60,row14_61,row14_62,row14_63,row14_64,row14_65,row14_66,row14_67,row14_68,row14_69,row14_70,row14_71,row14_72,row14_73,row14_74,row14_75,row14_76,row14_77,row14_78,row14_79,row14_80,row14_81,row14_82,row14_83,row14_84,row14_85,row14_86,row14_87,row14_88,row14_89,row14_90,row14_91,row14_92,row14_93,row14_94,row14_95,row14_96,row14_97,row14_98,row14_99,row14_100,row14_101,row14_102,row14_103,row14_104,row14_105,row14_106,row14_107,row14_108,row14_109,row14_110,row14_111,row14_112,row14_113,row14_114,row14_115,row14_116,row14_117,row14_118,row14_119,row14_120,row14_121,row14_122,row14_123,row14_124,row14_125,row14_126,row14_127,row14_128,row14_129,row14_130,row14_131,row14_132,row14_133,row14_134]
/-- Every stored wire of size 14, in both directions, is the signed wire. -/
theorem agrees14 : Agrees false 14 (by simp [good]) tab14 := by
  apply assemble rows14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold rows14
  simp only [List.forall_mem_cons]
  exact ⟨true14_0,true14_1,true14_2,true14_3,true14_4,true14_5,true14_6,true14_7,true14_8,true14_9,true14_10,true14_11,true14_12,true14_13,true14_14,true14_15,true14_16,true14_17,true14_18,true14_19,true14_20,true14_21,true14_22,true14_23,true14_24,true14_25,true14_26,true14_27,true14_28,true14_29,true14_30,true14_31,true14_32,true14_33,true14_34,true14_35,true14_36,true14_37,true14_38,true14_39,true14_40,true14_41,true14_42,true14_43,true14_44,true14_45,true14_46,true14_47,true14_48,true14_49,true14_50,true14_51,true14_52,true14_53,true14_54,true14_55,true14_56,true14_57,true14_58,true14_59,true14_60,true14_61,true14_62,true14_63,true14_64,true14_65,true14_66,true14_67,true14_68,true14_69,true14_70,true14_71,true14_72,true14_73,true14_74,true14_75,true14_76,true14_77,true14_78,true14_79,true14_80,true14_81,true14_82,true14_83,true14_84,true14_85,true14_86,true14_87,true14_88,true14_89,true14_90,true14_91,true14_92,true14_93,true14_94,true14_95,true14_96,true14_97,true14_98,true14_99,true14_100,true14_101,true14_102,true14_103,true14_104,true14_105,true14_106,true14_107,true14_108,true14_109,true14_110,true14_111,true14_112,true14_113,true14_114,true14_115,true14_116,true14_117,true14_118,true14_119,true14_120,true14_121,true14_122,true14_123,true14_124,true14_125,true14_126,true14_127,true14_128,true14_129,true14_130,true14_131,true14_132,true14_133,true14_134,by simp⟩
#print axioms agrees14
end Logged
